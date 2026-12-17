import Proofs.Upper.Shortening.Deletion

namespace VASS.Ordinary.Travel.Pricing.Shorten

variable {d k l L M B H : ℕ} {I K U : Type} {A : I → U → ℤ}
  {n y f : Inventory d K U} {D : K → Slot d I} {s : Slot d I} {w : List (Arc d)}
  {u v : List U} {bs : List (List U)}

variable [Fintype K]

theorem Inventory.splits.amount (h : n.splits y f) : n.amount = y.amount + f.amount := by
  have he a : (n.word a).length = (y.word a).length + (f.word a).length := by
    rw [← (h.1 a).length_eq,List.length_append]
  simp only [Inventory.amount,he,← h.2.length_eq,List.length_append,Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem Inventory.splits.obs (h : n.splits y f) (D : K → Slot d I) (A : I → U → ℤ) :
    n.obs D A = y.obs D A + f.obs D A := by
  funext i
  have he a : reading ((D a).row i) (n.word a) =
      reading ((D a).row i) (y.word a) + reading ((D a).row i) (f.word a) := by
    rw [← reading_perm _ (h.1 a),reading_append]
  simp only [Inventory.obs,Pi.add_apply,he,← (h.2.map (A i)).sum_eq,List.map_append,
    List.sum_append,Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem Inventory.only_extra (h : ∀ a, n.word a = []) (D : K → Slot d I) (A : I → U → ℤ) :
    n.amount = n.extra.length ∧ n.obs D A = total A n.extra := by
  constructor
  · simp [Inventory.amount,h]
  · funext i; simp [Inventory.obs,h,total]

theorem zero_counters : ZeroCounters := by
  intro d l L I K U iI iK hi _ D A n M hb ha hv hh h
  have he (a) := (hh a).empty (hb a).counters
  obtain ⟨he₁,he₂⟩ := n.only_extra he D A
  rw [he₁,he₂] at h
  obtain ⟨v,w,hp,hw,hb',hz⟩ := find_zero hi ha
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) h)
  let f : Inventory d K U := ⟨fun _ => [],w⟩
  obtain ⟨hf,hf'⟩ := f.only_extra (fun _ => rfl) D A
  refine ⟨⟨n.word,v⟩,f,⟨fun a => ?_,hp⟩,hf.symm ▸ hw,?_,hf'.trans hz,?_⟩
  · simp [f]
  · rw [hf];exact hb'
  · exact fun a => (hv a).increase (Nat.le_add_right _ _)

end VASS.Ordinary.Travel.Pricing.Shorten
