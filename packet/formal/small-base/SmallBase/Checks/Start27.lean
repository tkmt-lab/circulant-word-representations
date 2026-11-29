import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem start27 : walk (Adj 18 1 17) (neighbors 18 1 17 4) (⟨27, by decide⟩ : Fin 36) 37 (⟨27, by decide⟩ : Fin 36) [(⟨27, by decide⟩ : Fin 36)] true = true := by decide +kernel
end SmallBase
