import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem start34 : walk (Adj 18 1 17) (neighbors 18 1 17 4) (⟨34, by decide⟩ : Fin 36) 37 (⟨34, by decide⟩ : Fin 36) [(⟨34, by decide⟩ : Fin 36)] true = true := by decide +kernel
end SmallBase
