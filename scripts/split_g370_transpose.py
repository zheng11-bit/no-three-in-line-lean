"""Split Grid370.lean's monolithic 400-row transpose check into 13 parallel 32-row chunks."""
import os

ROOT = os.path.join("NoThreeInLine", "Continuum", "TightestLeaf")
g370_path = os.path.join(ROOT, "Grid370.lean")
txt = open(g370_path, encoding="utf-8").read()

marker = "private theorem g370Tree_row_depth2"
if marker in txt:
    head = txt[:txt.index(marker)]
    tail_new = """theorem g370Tree_row_depth2 (u : ℕ) (hu : u < 400) : (g370Tree.get512 u).HasDepth 2 :=
  Vec8.hasDepth_of_checkDepth 2 _ (Vec8.allIdx400_sound (fun _ r => r.checkDepth 2) g370Tree_hasDepth2 rfl u hu)

set_option maxHeartbeats 4000000 in
private theorem checkG370Phase1_true :
    g370Tree.allIdx400 (fun u row =>
      if u < 150 then row.allIdx400 (fun _ val => decide (val = 19960)) else true) = true := rfl

theorem g370Tree_phase1_pure : ∀ u < 150, ∀ v < 400, gridTreeGet g370Tree u v = 19960 := by
  intro u hu v hv
  have hRow := Vec8.allIdx400_sound _ g370Tree_hasDepth2 checkG370Phase1_true u (by omega)
  dsimp only at hRow
  rw [if_pos hu] at hRow
  exact decide_eq_true_eq.mp (Vec8.allIdx400_sound _ (g370Tree_row_depth2 u (by omega)) hRow v hv)

end NoThreeInLine.Continuum
"""
    open(g370_path, "w", encoding="utf-8").write(head + tail_new)

fn_expr = "fun u => (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val))"
imps, disp = [], []
for idx in range(13):
    lo, hi = idx * 32, min((idx + 1) * 32, 400)
    imps.append(f"import NoThreeInLine.Continuum.TightestLeaf.TransChunk{idx}")
    open(os.path.join(ROOT, f"TransChunk{idx}.lean"), "w", encoding="utf-8").write(
        f"""import NoThreeInLine.Continuum.TightestLeaf.Grid370

namespace NoThreeInLine.Continuum

set_option maxHeartbeats 2500000 in
theorem checkG370Trans_chunk_{idx} :
    allBinNat 400 ({fn_expr}) 5 {lo} = true := rfl

end NoThreeInLine.Continuum
"""
    )
    if idx == 12:
        disp.append(f"  exact allBinNat_sound 400 ({fn_expr}) 5 {lo} checkG370Trans_chunk_{idx} u (by omega) (by omega) (by omega)")
    else:
        disp.append(f"  if h{idx} : u < {hi} then\n    exact allBinNat_sound 400 ({fn_expr}) 5 {lo} checkG370Trans_chunk_{idx} u (by omega) (by omega) (by omega)\n  else")

open(os.path.join(ROOT, "Transpose.lean"), "w", encoding="utf-8").write(
    "\n".join(imps) + f"""

namespace NoThreeInLine.Continuum

open NoThreeInLineCert

private theorem checkG370Trans_row_true (u : ℕ) (hu : u < 400) :
    (g370Tree.get512 u).allIdx400 (fun v val => decide (gridTreeGet g370TreeT v u = val)) = true := by
{chr(10).join(disp)}

theorem g370Array_isTranspose_pure : IsTranspose 400 g370Array g370ArrayT := by
  unfold g370Array g370ArrayT
  apply isTranspose_gridTreeToArray
  intro u hu v hv
  have hRow := checkG370Trans_row_true u hu
  exact decide_eq_true_eq.mp (Vec8.allIdx400_sound _ (g370Tree_row_depth2 u hu) hRow v hv)

end NoThreeInLine.Continuum
"""
)

# Add import TightestLeaf.Transpose to CertM400PureTightestLeaf.lean
tl_path = os.path.join("NoThreeInLine", "Continuum", "CertM400PureTightestLeaf.lean")
tl_txt = open(tl_path, encoding="utf-8").read()
if "TightestLeaf.Transpose" not in tl_txt:
    tl_txt = "import NoThreeInLine.Continuum.TightestLeaf.Transpose\n" + tl_txt
    open(tl_path, "w", encoding="utf-8").write(tl_txt)

print("Split Grid370 transpose into 13 parallel chunks OK!")
