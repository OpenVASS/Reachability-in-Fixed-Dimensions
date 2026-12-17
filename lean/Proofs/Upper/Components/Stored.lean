import Proofs.Upper.Components.Embed
import Proofs.Upper.Graph.Product

namespace VASS.Ordinary

variable {d : ℕ} {G w u : List (Arc d)} {a : Arc d} {p q r : ℕ}
    {x y z : Config d} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem stored_components : StoredComponents := by
  intro d G x w y f Q hw hf hb
  obtain ⟨u,hu,he⟩ := Store.forward hw hb
  obtain ⟨js,bs,h⟩ := component_split _ _ _ _ hu
  refine ⟨u,js,bs,he,h,h.count.trans (Nat.succ_le_succ (Store.length_bound ..)),
    fun J hj => (h.slots J hj).embedded hf,?_⟩
  intro v hv
  exact ((Store.product_correct G f Q x y _).mpr ⟨hb.start,v,hv,rfl⟩).1

end VASS.Ordinary
