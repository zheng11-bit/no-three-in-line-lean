import NoThreeInLine.Continuum.BradyQ32Scalar

namespace NoThreeInLine.Continuum.ScalarStage370

set_option Elab.async false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope0 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 0 = 1002418921 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope1 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 1 = 1002418921 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope2 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 2 = 1002418921 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope3 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 3 = 1002418921 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope4 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 4 = 1002418921 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope5 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 5 = 1002418921 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope6 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 6 = 1002418921 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem firstBandHorizontalSlope7 :
    bradyQ32StageScalarSlope 370 4 371 364 0 3 0 0 7 = 1002418921 := by
  decide +kernel

private theorem scalarSlopes_zero_eq_list (s qsub u v ia ib q count : ℕ) (d : Fin 4) :
    bradyQ32StageScalarSlopes s qsub u v ia ib q d 0 count =
      ((List.range count).map (fun r => bradyQ32StageScalarSlope s qsub u v ia ib q d (0 + r))).sum :=
  rfl

set_option maxRecDepth 4096 in
theorem firstBandHorizontalChunk0 :
    bradyQ32StageScalarSlopes 370 4 371 364 0 3 0 0 0 8 = 8019351368 := by
  rw [scalarSlopes_zero_eq_list, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.zero_add,
    firstBandHorizontalSlope0, firstBandHorizontalSlope1, firstBandHorizontalSlope2,
    firstBandHorizontalSlope3, firstBandHorizontalSlope4, firstBandHorizontalSlope5,
    firstBandHorizontalSlope6, firstBandHorizontalSlope7, Nat.reduceAdd]

end NoThreeInLine.Continuum.ScalarStage370
