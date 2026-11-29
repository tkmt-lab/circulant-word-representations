import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem start33 : walk (Adj 18 1 17) (neighbors 18 1 17 4) (⟨33, by decide⟩ : Fin 36) 37 (⟨33, by decide⟩ : Fin 36) [(⟨33, by decide⟩ : Fin 36)] true = true := by decide +kernel
end SmallBase
