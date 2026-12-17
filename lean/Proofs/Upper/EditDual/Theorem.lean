import Proofs.Upper.EditDual.Converse

namespace VASS.Linear.Edit

theorem edit_dual : EditDual := by
  intro I J U _ _ _ h K T v ht
  exact ⟨fun hi hp => hp.ordered ht hi,
    fun _ hp _ _ hc hy => hp.total ht hc hy⟩

end VASS.Linear.Edit
