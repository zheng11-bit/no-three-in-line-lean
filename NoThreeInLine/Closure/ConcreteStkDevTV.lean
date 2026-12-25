import NoThreeInLine.Closure.ConcreteStkDevTransport

namespace NoThreeInLine.Closure

open Classical NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Process
open NoThreeInLine.Analytic NoThreeInLine.DEM
open scoped BigOperators
attribute [local implicit_reducible] StkResIdx.pathLen stkResParentIdx
set_option maxHeartbeats 1450000
set_option maxRecDepth 131072
variable {n M R m d a b : ℕ}

attribute [local implicit_reducible] stkResPrefix

private noncomputable def evalPrefix (hn : 0 < n) (R : ℕ) (hm : 0 < m)
    (s : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (g : Fin n × Fin n → ℝ) : ℝ :=
  ∑ f ∈ stkResValidSet hn certScheduleBaseActual.R0 M R hm d certScheduleBaseActual.Mstk s st, g (f (Fin.last (2 * (s.len.val+1))))

variable (hn : 0 < n) (R : ℕ) (hm : 0 < m) (r : StkResIdx n certScheduleBaseActual.R0 M m d certScheduleBaseActual.Mstk)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))

/-- Pull the choices on the last triple outside the prefix's valid set. -/
private lemma sumTV_split (h : 1 ≤ r.len.val) (a : ℕ) :
    (∑ τ : StkDevChoice r a, stkResTV hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) a st) =
    ∑ u : StkDevChoice (stkResPrefix r h) a,
      ∑ v : StkDevChoice (stkResTail1 r h r.root) a,
        evalPrefix hn R hm (stkResParentIdx (stkResPrefix r h) a u) st
          (fun y => stkResVRef hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx (stkResTail1 r h y) a v) a) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (stkDevChoiceSplit r h a) _ _ fun τ => ?_
  unfold stkResTV
  rw [dif_pos (show 1 ≤ (stkResParentIdx r a τ).len.val from h)]
  change evalPrefix hn R hm (stkResPrefix (stkResParentIdx r a τ) h) st
    (fun y => stkResVRef hn M R hm d certScheduleBaseActual.Mstk (stkResTail1 (stkResParentIdx r a τ) h y) a) = _
  rw [stkDev_prefix_parent]
  refine congrArg (evalPrefix hn R hm _ st) ?_
  funext y
  rw [stkDev_tail_parent]
  <;> rfl

/-- Replacing every new placement by its ideal factor commutes with TV up to
the same open-slot error as the full path. This includes paths of length one. -/
theorem stkDev_tv_close {e : ℝ} (ha : stkResK0 r ≠ 0)
    (hf : StkDevFrozen r (stkResK0 r) b) (he : 0 ≤ e) (he1 : 16 * (2 * (certScheduleBaseActual.Mstk : ℝ) + 1) * e ≤ 1)
    (he2 : e ≤ 1 / 16) (hs : StkDevSlots hn M R (stkResK0 r) b e) :
    StkDevClose (stkDevError e)
      ((∑ τ : StkDevChoice r (stkResK0 r),
        stkResTV hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r (stkResK0 r) τ) (stkResK0 r) st) *
        stkDevIdeal hn R r (stkResK0 r) b)
      (stkResTVWinCenter hn M R hm d certScheduleBaseActual.Mstk r b st) := by
  unfold stkResTVWinCenter
  dsimp only
  rw [if_neg ha]
  let a := stkResK0 r
  by_cases h : 1 ≤ r.len.val
  · rw [dif_pos h, sumTV_split hn R hm r st h, stkDev_ideal_split r h,
      mul_comm (stkDevIdeal hn R (stkResPrefix r h) a b), ← mul_assoc]
    refine StkDevClose.mul_right ?_ (stkDevIdeal_nonneg_prod hn R (stkResPrefix r h) a b)
    rw [Finset.sum_mul]
    refine stkDevClose_sum _ fun u _ => ?_
    unfold evalPrefix
    rw [Finset.sum_comm,Finset.sum_mul]
    refine stkDevClose_sum _ fun f _ => ?_
    let y := f (Fin.last (2*((stkResPrefix r h).len.val+1)))
    exact stkDev_reference_close hm (stkResTail1 r h y) (stkDev_frozen_tail r h y hf) he he1 he2 hs
  · rw [dif_neg h]
    have h0 : r.len.val = 0 := by omega
    have hbase (τ : StkDevChoice r a) :=
      stkResTV_of_len_zero hn M R hm d certScheduleBaseActual.Mstk (stkResParentIdx r a τ) h0 a st
    erw [Finset.sum_congr rfl (fun τ _ => hbase τ)]
    exact stkDev_reference_close hm r hf he he1 he2 hs

end NoThreeInLine.Closure
