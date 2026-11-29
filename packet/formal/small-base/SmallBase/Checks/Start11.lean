import SmallBase.Rows

namespace SmallBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem start11 : walk (Adj 18 1 17) (neighbors 18 1 17 4) (⟨11, by decide⟩ : Fin 36) 37 (⟨11, by decide⟩ : Fin 36) [(⟨11, by decide⟩ : Fin 36)] true = true := by decide +kernel
end SmallBase
