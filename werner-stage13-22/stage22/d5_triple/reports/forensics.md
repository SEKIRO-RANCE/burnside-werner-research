# 历史五维完整证明流故障

独立默认内核是 Lean 4 发行版中重新检查导出证明的程序。Nanoda 是另一套 Lean 证明检查器。历史完整流有 315,096,987 字节，包含 59,112 个声明。两套程序报告的失败如下。

## 精确错误文本

Windows 默认内核退出 1。

```text
Lean default kernel rejects the solution: while replaying declaration 'CauSeq.instIntCast':
(kernel) function expected
  @IsAbsoluteValue α CommSemiring.toSemiring SemilatticeInf.toPartialOrder
```

`CauSeq.instIntCast` 将整数嵌入柯西序列。Windows 作业提交峰值为 526,065,664 字节，作业限额为 1,650,000,000 字节。 [Windows 历史回执](../../../stage21/triple_close/outputs/end_to_end_replay_05.txt)

Linux 默认内核退出 1。

```text
Lean default kernel rejects the solution: while replaying declaration '_private.D5CupTwoCoefficientsA00B08_19.0.WernerStage19.group0Part210._proof_1_1':
(kernel) application type mismatch
  id (Eq.refl Bool.true)
argument has type
  Eq Bool.true Bool.true
but function has type
  failed to pretty print expression (use 'set_option pp.rawOnError true' for raw representation)
```

该内部声明参与证明一项双杯整数查表等式。Linux 记录的进程峰值为 1,446,512 KiB（二进制千字节），Windows 与 Linux 子系统的保守采样合计峰值为 4,050,927,872 字节。 [Linux 历史回执](../../../stage21/triple_close/outputs/end_to_end_linux_default_03_cache_recovery.txt)

Nanoda 在 Windows 退出 −1073740940，即十六进制的 `0xC0000374`，对应堆损坏。作业提交峰值为 1,477,328,896 字节，低于 1,650,000,000 字节作业限额。Linux 退出 134，日志峰值为 394,156 KiB。

```text
thread 'main' (6659) panicked at src/util.rs:338:93:
called `Option::unwrap()` on a `None` value
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace
double free or corruption (out)
Command exited with non-zero status 134
```

来源为 [Windows 历史回执](../../../stage21/triple_close/outputs/end_to_end_replay_05.txt) 和 [Linux Nanoda 回执](../../../stage21/triple_close/outputs/end_to_end_linux_nanoda_01.txt)。

## 对照证据

历史环境与纯数学库环境分别导出的 `CauSeq.instIntCast` 闭包各为 2,425,977 字节，摘要相同，默认内核均退出 0。把 Windows 全流中的同一声明及其闭包提到第一批，该批也通过；后续重放在另一位置出现访问异常。Linux 报错的标量内部证明另作 1,712,368 字节的小流时也通过独立默认内核。现有证据把故障定位到完整流的处理条件。 柯西序列小流 · 全流顺序对照 · 标量小流

阶段 22 用调整初始表达式索引表分配容量的同格式导出器重新生成原流，共 315,096,987 字节，SHA-256（文件指纹算法）与阶段 21 记录完全相同。完整流和联合隔离流在解析后对照两个报错声明的标签及所有字段。将序列化的名字、宇宙层级与表达式引用还原后，两条声明的类型、证明正文和其他字段完全相同。包含两个目标声明的 3,070,282 字节联合隔离流通过默认内核。两份临时流合计 318,167,269 字节，导出作业最大峰值 2,751,709,184 字节，收尾原始流为 0。 [原流逐声明精确对比](../outputs/forensics_full_01.txt)

| 候选机制 | 已取得的判别证据 |
| --- | --- |
| 作业内存触顶或内部索引存储损坏 | Windows 两个失败作业采样峰值均低于限额，Linux Nanoda 在约 404 MB 进程峰值时报告空值和重复释放。精确的首次非法访问位置尚未确认。 |
| 大流导出写错表达式、投影或库声明 | 完整流能解析出 59,112 个声明。完整流内柯西序列声明的闭包能在靠前的位置通过。两处报错声明在完整流与小流中的类型和证明结构相同，其他传递依赖尚未逐项比较。 |
| 单个证明项触发索引、栈或内存阈值 | 两个报错声明各自的小流通过，完整流因检查器平台或重放顺序而报不同位置。是否还存在累积执行阈值需要另作对照。 |

## 减重测量

历史端到端的最大 15 项按导出首次出现的表达式节点计费，合计 6,993,116 字节。完整流与目标相差 95,096,987 字节，因此需要改写引入大段传递依赖的证明。历史前三项为连续线性映射构造的证明、交换环的有限生成性质，以及旧提升证明中的相位求和。 历史贡献明细

第一批历史上锥得到 134,880,603 字节。允许公理为命题外延性、经典选择和商类型等价原理。其导出作业峰值为 1,826,598,912 字节，合计保守采样峰值为 2,985,495,552 字节。 上锥历史流日志 · 上锥原流摘要

这份历史上锥的两个 Windows 检查器均返回 −1073741819（`0xC0000005`，访问冲突）。默认内核至退出耗时 1192.50 秒，作业提交峰值为 1,626,640,384 字节，距作业限额约 23.4 MB。Nanoda 26.37 秒退出，作业提交峰值为 486,531,072 字节。Comparator 因首轮配置类型错误退出 2，配置已修正。该批次收尾原始流残留为 0。历史上锥的失败出现于更小的流，体积线需要与具体回放共同验证。 上锥历史流日志

修正配置后，Linux 对照重新导出同一文件，Comparator 启动了默认内核检查。Windows 与 Windows 的 Linux 子系统合计的保守采样在 142.67 秒达到 4,550,824,192 字节，触发 4.55 GB 预停，低于 4.8 GB 硬线。其后两项 Linux 独立重放未启动，原始导出已删除。 Linux 上锥对照

矩形证书的首个标量版本以有限矩阵平方分解、逐拷贝产品行向量和标量相干放大替代迹范数证明。历史主定理的声明段逐字相同，Windows 原生编译退出 0，白名单三项一致。完整流零落盘测得 280,317,287 字节，比原流少 34,779,700 字节，距离 220,000,000 字节还有 60,317,287 字节。 [签名对照](../outputs/challenge_statement_identity.txt) · 原生编译 · 完整流计数

对历史整数等式 `group0Part210` 的直接自反证明试验发生了可复现的栈溢出，作业峰值约 322 MB。这个新试验采用直接归约，历史内部证明则采用布尔反射，两者的故障条件各有单独回执。 直接归约试验

上锥的有限列空间分解，把原来借助子模维数的投影改为逐列正交消去。该版本导出 115,868,977 字节，较历史上锥减去 19,011,626 字节，距离 100,000,000 字节目标还有 15,868,977 字节。Windows 原生编译通过。导出作业提交峰值为 1,679,593,472 字节，仅用白名单三项公理。 列空间证明 · [上锥计数](../outputs/batch_A_projection_count_02.txt)

相同方法的下锥导出计数为 111,285,774 字节。输入偏转置锥及源核的联合导出计数为 116,022,971 字节。两个产出进程均退出 0，白名单三项一致，计数期间未保留原始文件。重写的四项锥声明签名逐字一致。 [下锥计数](../outputs/batch_B_projection_count_02.txt) · [偏转置锥与源核计数](../outputs/batch_C_projection_count_02.txt) · [锥声明逐字对照](../outputs/cone_statement_identity.txt)

同一上锥完整流在 Linux 启动 Comparator 后，日志进入其内置默认内核。按本机 Lake 源码的调用顺序，命题匹配和公理检查在此之前完成。146.24 秒后，合计采样达到 4,550,308,096 字节，触发 4.55 GB 预停，独立默认内核和 Nanoda 未启动。该批次原始流已清理。 上锥回放对照

当前计数版本结合逐列投影、初等矩阵平方分解、二维代数相干不等式、直接负期望种子以及区间坐标切片。完整流为 188,664,211 字节，达到 220,000,000 字节门槛，较历史流减少 126,432,776 字节。原生编译和导出产出进程退出 0，仅使用白名单三项公理。声明正文中从定理名到证明赋值前的 332 个 UTF-8 字节，与阶段 20 逐字一致。导出作业提交峰值为 2,660,155,392 字节，合计采样峰值为 3,027,381,248 字节，Windows 的 Linux 子系统驻留峰值为 0。 [原生编译](../outputs/build_Challenge_11.txt) · [完整流计数](../outputs/end_to_end_scalar_count_02.txt) · [声明逐字对照](../outputs/challenge_statement_identity.txt)

上锥第二次 Linux 对照比对了同一原流摘要，并使用规程授权的一次标准页缓存回收。命令退出 0，Windows 的 Linux 子系统驻留在回收前、刚完成及五秒后依次为 3,548,393,472、3,681,497,088、2,696,491,008 字节。 一次页缓存记录

上锥第二次对照的内置默认内核线程进入内存回收等待。此时任务临时控制组记录 340,406 次软阈值事件、0 次硬阈值事件和 0 次内存耗尽，最近十秒的总内存等待比例为 52.27%。只将该临时任务的软阈值从 1.0 GB 调至 1.15 GB。系统回读确认任务硬限额 1.25 GB 保持，宿主合计预停线仍为 4.55 GB。运行时改动位于该临时任务目录。 线程状态 · 任务限额与回读

该次回放三项均返回失败码，原始流清理回执为 0。Comparator 的内置默认内核与单独的默认内核同样返回 139（段错误）。Nanoda 输出 `double free or corruption (out)` 后返回 134（终止信号），独立检查的进程驻留峰值分别为 291,064 KiB 和 142,820 KiB。三项均由检查器结束，合计采样峰值分别为 3,887,554,816、3,082,002,688 和 3,043,729,664 字节。上锥精简流的失败因此已在合计内存低于预停线时复现。 [完整退出回执](../outputs/batch_A_projection_linux_02.txt)
