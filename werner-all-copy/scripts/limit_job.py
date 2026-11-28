"""Run a Windows process tree on one logical processor with a commit limit."""

import argparse
import ctypes as C
from ctypes import wintypes as W
import json
import os
import subprocess
import sys


INFO_CLASS = 9
LIMIT_AFFINITY = 0x10
LIMIT_PROCESS_MEMORY = 0x100
LIMIT_JOB_MEMORY = 0x200
KILL_ON_JOB_CLOSE = 0x2000


class BasicLimits(C.Structure):
    _fields_ = [
        ("process_time", C.c_int64), ("job_time", C.c_int64), ("flags", W.DWORD),
        ("min_working_set", C.c_size_t), ("max_working_set", C.c_size_t),
        ("active_processes", W.DWORD), ("affinity", C.c_size_t),
        ("priority", W.DWORD), ("scheduling", W.DWORD),
    ]


class ExtendedLimits(C.Structure):
    _fields_ = [
        ("basic", BasicLimits), ("io_counters", C.c_uint64 * 6),
        ("process_memory", C.c_size_t), ("job_memory", C.c_size_t),
        ("peak_process_memory", C.c_size_t), ("peak_job_memory", C.c_size_t),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gib", type=int, choices=(2, 14), default=14)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if os.name != "nt" or not command:
        parser.error("a command and a Windows host are required")

    cap = args.gib * 2**30
    kernel = C.WinDLL("kernel32", use_last_error=True)
    kernel.CreateJobObjectW.argtypes = [C.c_void_p, W.LPCWSTR]
    kernel.CreateJobObjectW.restype = W.HANDLE
    kernel.GetCurrentProcess.restype = W.HANDLE
    kernel.SetInformationJobObject.argtypes = [W.HANDLE, C.c_int, C.c_void_p, W.DWORD]
    kernel.AssignProcessToJobObject.argtypes = [W.HANDLE, W.HANDLE]
    kernel.QueryInformationJobObject.argtypes = [W.HANDLE, C.c_int, C.c_void_p, W.DWORD, C.c_void_p]
    mask_pointer = C.POINTER(C.c_size_t)
    kernel.GetProcessAffinityMask.argtypes = [W.HANDLE, mask_pointer, mask_pointer]

    process = kernel.GetCurrentProcess()
    available, system = C.c_size_t(), C.c_size_t()
    if not kernel.GetProcessAffinityMask(process, C.byref(available), C.byref(system)):
        raise C.WinError(C.get_last_error())
    limits = ExtendedLimits()
    limits.basic.flags = LIMIT_AFFINITY | LIMIT_PROCESS_MEMORY | LIMIT_JOB_MEMORY | KILL_ON_JOB_CLOSE
    limits.basic.affinity = available.value & -available.value
    limits.process_memory = cap
    limits.job_memory = cap
    job = kernel.CreateJobObjectW(None, None)
    if not job or not kernel.SetInformationJobObject(job, INFO_CLASS, C.byref(limits), C.sizeof(limits)):
        raise C.WinError(C.get_last_error())
    if not kernel.AssignProcessToJobObject(job, process):
        raise C.WinError(C.get_last_error())

    print(f"WINDOWS_JOB_COMMIT_CAP_BYTES {cap} AFFINITY_MASK {limits.basic.affinity:#x}",
          file=sys.stderr, flush=True)
    try:
        return subprocess.run(command, check=False).returncode
    finally:
        if not kernel.QueryInformationJobObject(job, INFO_CLASS, C.byref(limits), C.sizeof(limits), None):
            raise C.WinError(C.get_last_error())
        print("WINDOWS_JOB_PEAK " + json.dumps({
            "process_commit_bytes": limits.peak_process_memory,
            "job_commit_bytes": limits.peak_job_memory,
        }), file=sys.stderr, flush=True)
        # Close on process exit so any process left in the job is also stopped.


if __name__ == "__main__":
    sys.exit(main())
