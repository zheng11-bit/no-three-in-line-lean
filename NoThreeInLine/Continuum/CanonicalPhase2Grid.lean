import NoThreeInLine.Continuum.PureDirCapCore
import NoThreeInLine.Continuum.GridDensityInt
import Mathlib.Tactic.IntervalCases

namespace NoThreeInLine.Continuum
namespace CanonicalPhase2Grid

private lemma pick8_stride {α : Type} (f : ℕ → α) (b s i : ℕ) (hi : i < 8) :
    pick8 (f (b + s * 0)) (f (b + s * 1)) (f (b + s * 2)) (f (b + s * 3))
      (f (b + s * 4)) (f (b + s * 5)) (f (b + s * 6)) (f (b + s * 7)) i =
      f (b + s * i) := by
  interval_cases i <;> rfl

private def tab8 {α : Type} (f : ℕ → α) (b : ℕ) : Vec8 α :=
  .leaf (f (b + 1 * 0)) (f (b + 1 * 1)) (f (b + 1 * 2)) (f (b + 1 * 3))
    (f (b + 1 * 4)) (f (b + 1 * 5)) (f (b + 1 * 6)) (f (b + 1 * 7))

private def tab64 {α : Type} (f : ℕ → α) (b : ℕ) : Vec8 α :=
  .node (tab8 f (b + 8 * 0)) (tab8 f (b + 8 * 1)) (tab8 f (b + 8 * 2)) (tab8 f (b + 8 * 3))
    (tab8 f (b + 8 * 4)) (tab8 f (b + 8 * 5)) (tab8 f (b + 8 * 6)) (tab8 f (b + 8 * 7))

def tab512 {α : Type} (f : ℕ → α) (b : ℕ) : Vec8 α :=
  .node (tab64 f (b + 64 * 0)) (tab64 f (b + 64 * 1)) (tab64 f (b + 64 * 2))
    (tab64 f (b + 64 * 3)) (tab64 f (b + 64 * 4)) (tab64 f (b + 64 * 5)) (tab64 f (b + 64 * 6))
    (tab64 f (b + 64 * 7))

private lemma tab8_get {α : Type} (f : ℕ → α) (b i : ℕ) (hi : i < 8) :
    (tab8 f b).get8 i = f (b + i) := by
  simpa only [tab8, Vec8.get8, one_mul] using pick8_stride f b 1 i hi

private lemma tab64_get {α : Type} (f : ℕ → α) (b i : ℕ) (hi : i < 64) :
    (tab64 f b).get64 i = f (b + i) := by
  simp only [tab64, Vec8.get64]
  rw [pick8_stride (tab8 f) b 8 (i / 8) (by omega), tab8_get _ _ _ (by omega)]
  congr 1
  omega

theorem tab512_get {α : Type} (f : ℕ → α) (b i : ℕ) (hi : i < 512) :
    (tab512 f b).get512 i = f (b + i) := by
  simp only [tab512, Vec8.get512]
  rw [pick8_stride (tab64 f) b 64 (i / 64) (by omega), tab64_get _ _ _ (by omega)]
  congr 1
  omega

theorem tab512_hasDepth {α : Type} (f : ℕ → α) (b : ℕ) :
    (tab512 f b).HasDepth 2 := by
  simp [tab512, tab64, tab8, Vec8.HasDepth]

def stageCell (s u v : ℕ) : ℕ :=
  if u < 400 ∧ v < 400 then
    if u < 150 then 19960
    else
      let batch := gridTreeGet certStageGrid u v
      if 0 < batch ∧ batch ≤ s + 1 then gridTreeGet certValGrid u v else 0
  else 0

def stageGrid (s : ℕ) : Vec8 (Vec8 ℕ) :=
  tab512 (fun u => tab512 (stageCell s u) 0) 0

def stageGridT (s : ℕ) : Vec8 (Vec8 ℕ) :=
  tab512 (fun v => tab512 (fun u => stageCell s u v) 0) 0

theorem stageGrid_get (s u v : ℕ) (hu : u < 512) (hv : v < 512) :
    gridTreeGet (stageGrid s) u v = stageCell s u v := by
  simp only [gridTreeGet, stageGrid, tab512_get _ _ _ hu, tab512_get _ _ _ hv, zero_add]

theorem stageGridT_get (s u v : ℕ) (hu : u < 512) (hv : v < 512) :
    gridTreeGet (stageGridT s) u v = stageCell s v u := by
  simp only [gridTreeGet, stageGridT, tab512_get _ _ _ hu, tab512_get _ _ _ hv, zero_add]

theorem stageGrid_transpose (s : ℕ) :
    IsTranspose 400 (gridTreeToArray 400 (stageGrid s)) (gridTreeToArray 400 (stageGridT s)) := by
  intro u hu v hv
  rw [gridTreeToArray_get _ hu hv, gridTreeToArray_get _ hv hu]
  rw [stageGridT_get _ _ _ (by omega) (by omega), stageGrid_get _ _ _ (by omega) (by omega)]

theorem stageGrid_phase1 (s u v : ℕ) (hu : u < 150) (hv : v < 400) :
    gridTreeGet (stageGrid s) u v = 19960 := by
  rw [stageGrid_get _ _ _ (by omega) (by omega)]
  simp [stageCell, hu, hv, (show u < 400 by omega)]

end CanonicalPhase2Grid
end NoThreeInLine.Continuum
