import Stage7WitnessData
import Mathlib.Tactic.FinCases

namespace WernerStage7

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def sevenOuterWitness : RationalWitness 7 where
  v p :=
    let a : Fin 7 → Fin 7 → ℚ := ![![11, 6, 0, -13, -3, 5, -2], ![-3, 20, 0, -7, -2, 2, 0], ![7, -8, 15, 17, 5, -6, 2], ![-6, 7, 0, 2, -4, 5, -2], ![-5, 6, 0, -14, 12, 5, -2], ![-19, 23, 0, -50, -13, 34, -6], ![0, 0, 0, 0, 0, 0, 16]]
    a p.1 p.2 / 32
  y p :=
    let a : Fin 7 → Fin 7 → ℚ := ![![-2, 7, 0, 0, -2, 2, 0], ![4, -9, 2, 12, 2, -12, 2], ![2, -5, 0, 0, 2, 0, 0], ![0, 4, 2, 13, -2, -8, 2], ![-3, 7, 0, -2, -2, 3, 0], ![-3, 11, 0, 4, -4, 0, 0], ![0, 0, 0, 0, 0, 0, 0]]
    a p.1 p.2 / 32
  z p :=
    let a : Fin 7 → Fin 7 → ℚ := ![![-2, 0, 0, -5, 0, 0, 0], ![9, -10, -3, 14, 7, 2, 2], ![0, 3, 0, 4, 0, 0, 0], ![4, 0, 0, 11, 3, 0, 0], ![-2, 0, 0, -7, 0, 0, 0], ![3, -13, 0, -11, 4, 0, 0], ![0, 0, 0, 0, 0, 0, 0]]
    a p.1 p.2 / 32

private theorem sevenOuterWitness_row0 (i : Fin 7) :
    sevenOuterWitness.coefficientRow 0 i = (![(308797/524288 : ℚ), (998441/262144 : ℚ), (65351/131072 : ℚ), (1941257/1048576 : ℚ), (96823/131072 : ℚ), (4919049/1048576 : ℚ), (0/1 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenOuterWitness_coeff0 :
    sevenOuterWitness.coefficient 0 = (399033/32768 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenOuterWitness_row0]
  decide +kernel

private theorem sevenOuterWitness_row1 (i : Fin 7) :
    sevenOuterWitness.coefficientRow 1 i = (![(-231943/524288 : ℚ), (-279685/524288 : ℚ), (-284425/524288 : ℚ), (-495849/524288 : ℚ), (-480135/1048576 : ℚ), (-331497/65536 : ℚ), (0/1 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenOuterWitness_coeff1 :
    sevenOuterWitness.coefficient 1 = (-8367891/1048576 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenOuterWitness_row1]
  decide +kernel

private theorem sevenOuterWitness_row2 (i : Fin 7) :
    sevenOuterWitness.coefficientRow 2 i = (![(-43863/1048576 : ℚ), (-1029367/1048576 : ℚ), (-245/131072 : ℚ), (-259253/1048576 : ℚ), (-74283/1048576 : ℚ), (-18969/1048576 : ℚ), (0/1 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenOuterWitness_coeff2 :
    sevenOuterWitness.coefficient 2 = (-1427695/1048576 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenOuterWitness_row2]
  decide +kernel

private theorem sevenOuterWitness_row3 (i : Fin 7) :
    sevenOuterWitness.coefficientRow 3 i = (![(-202737/1048576 : ℚ), (-684125/524288 : ℚ), (-78607/524288 : ℚ), (-698935/1048576 : ℚ), (-68655/262144 : ℚ), (-174657/131072 : ℚ), (0/1 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenOuterWitness_coeff3 :
    sevenOuterWitness.coefficient 3 = (-1024753/262144 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenOuterWitness_row3]
  decide +kernel

def sevenInnerWitness : RationalWitness 7 where
  v p :=
    let a : Fin 7 → Fin 7 → ℚ := ![![272, 54, -71, -12, 14, -11, 50], ![23, 320, -85, -17, 18, -15, 60], ![39, 112, 109, -28, 31, -25, 102], ![145, 414, -557, 168, 109, -84, 384], ![47, 134, -176, -31, 289, -29, 123], ![119, 341, -457, -71, 90, 183, 316], ![60, 174, -230, -38, 46, -37, 413]]
    a p.1 p.2 / 512
  y p :=
    let a : Fin 7 → Fin 7 → ℚ := ![![6, 16, -17, 5, 7, 3, 17], ![36, 104, -61, 6, 51, 12, 100], ![36, 58, -252, 101, -9, 44, 95], ![-48, -174, -71, 70, -114, 11, -135], ![23, 51, -110, 39, 11, 20, 63], ![-24, -104, -105, 70, -79, 17, -69], ![17, 42, -63, 20, 14, 12, 47]]
    a p.1 p.2 / 512
  z p :=
    let a : Fin 7 → Fin 7 → ℚ := ![![9, 38, 15, -33, 22, -16, 24], ![31, 120, -38, -102, 49, -62, 82], ![29, 87, -209, -69, -7, -71, 71], ![-3, 23, 234, -24, 67, 24, 1], ![26, 99, -36, -84, 39, -52, 68], ![8, 52, 135, -47, 57, -4, 27], ![26, 111, 44, -96, 64, -46, 72]]
    a p.1 p.2 / 512

private theorem sevenInnerWitness_row0 (i : Fin 7) :
    sevenInnerWitness.coefficientRow 0 i = (![(1998528283/17179869184 : ℚ), (40010102475/34359738368 : ℚ), (46627541993/17179869184 : ℚ), (305840336145/68719476736 : ℚ), (71850551271/68719476736 : ℚ), (88774522441/34359738368 : ℚ), (18570807803/17179869184 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenInnerWitness_coeff0 :
    sevenInnerWitness.coefficient 0 = (226011912391/17179869184 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenInnerWitness_row0]
  decide +kernel

private theorem sevenInnerWitness_row1 (i : Fin 7) :
    sevenInnerWitness.coefficientRow 1 i = (![(-7001935895/68719476736 : ℚ), (-29842565065/68719476736 : ℚ), (-64722794345/68719476736 : ℚ), (-72538356459/17179869184 : ℚ), (-8715891395/17179869184 : ℚ), (-24190476283/8589934592 : ℚ), (-65456445243/68719476736 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenInnerWitness_coeff1 :
    sevenInnerWitness.coefficient 1 = (-171391135557/17179869184 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenInnerWitness_row1]
  decide +kernel

private theorem sevenInnerWitness_row2 (i : Fin 7) :
    sevenInnerWitness.coefficientRow 2 i = (![(-191473663/34359738368 : ℚ), (-6942729875/34359738368 : ℚ), (-33831900377/68719476736 : ℚ), (-1523221999/8589934592 : ℚ), (-1389597419/8589934592 : ℚ), (-910539157/68719476736 : ℚ), (-3611423693/68719476736 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenInnerWitness_coeff2 :
    sevenInnerWitness.coefficient 2 = (-75924825647/68719476736 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenInnerWitness_row2]
  decide +kernel

private theorem sevenInnerWitness_row3 (i : Fin 7) :
    sevenInnerWitness.coefficientRow 3 i = (![(-2520266559/68719476736 : ℚ), (-16321194359/34359738368 : ℚ), (-76197691105/68719476736 : ℚ), (-5359576987/4294967296 : ℚ), (-13235394807/34359738368 : ℚ), (-44836148677/68719476736 : ℚ), (-2886776513/8589934592 : ℚ)] : Fin 7 → ℚ) i := by
  fin_cases i <;> decide +kernel

theorem sevenInnerWitness_coeff3 :
    sevenInnerWitness.coefficient 3 = (-291514728569/68719476736 : ℚ) := by
  simp_rw [RationalWitness.coefficient, sevenInnerWitness_row3]
  decide +kernel

end WernerStage7
