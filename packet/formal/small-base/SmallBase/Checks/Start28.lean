import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem start28 : walk (Adj 18 1 17) (neighbors 18 1 17 4) (⟨28, by decide⟩ : Fin 36) 37 (⟨28, by decide⟩ : Fin 36) [(⟨28, by decide⟩ : Fin 36)] true = true := by decide +kernel
end SmallBase
