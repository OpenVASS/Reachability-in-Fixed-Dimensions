import Proofs.Upper.PlanarInterval.Route

/-! The closed interval of cuts a through b is associated with
exactly the edge positions a through b-1. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}
    {l u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d} {m₁ m₂ : List (Stock d)} {k₁ k₂ n₁ n₂ : ℕ} {ν : ℕ → ℕ}

namespace Piece

theorem runs (hw : Run G A.start A.word A.finish) (ha : a ≤ b) (hb : b ≤ A.word.length) :
    ∃ u w v α β, A.word = (u++w)++v ∧ u.length = a ∧ u.length+w.length = b ∧
      Run G A.start u α ∧ Run G α w β := by
  let u := A.word.take a
  let w := (A.word.take b).drop a
  let v := A.word.drop b
  have h : u++w = A.word.take b := by
    simpa only [List.take_take,min_eq_left ha] using List.take_append_drop a (A.word.take b)
  have he : A.word = (u++w)++v := by rw [h];exact (List.take_append_drop _ _).symm
  have hu : u.length = a := by unfold u;rw [List.length_take,min_eq_left (ha.trans hb)]
  have h₁ : u.length + w.length = b := by
    rw [← List.length_append,h,List.length_take,min_eq_left hb]
  rw [he] at hw
  obtain ⟨β,hr,_⟩ := hw.cut
  obtain ⟨α,hu',hw'⟩ := hr.cut
  exact ⟨u,w,v,α,β,he,hu,h₁,hu',hw'⟩

theorem interval (hgo : PerSlot G A H S μ R k) (hM : Monotone μ) (hR : Monotone R)
    (hg : cycleSpace G ≤ H) (hl : G.length ≤ L) (hw : Run G A.start A.word A.finish)
    (hb : b ≤ A.word.length) (ho : OfferedList G A a b m)
    (hx : x ∈ silentSpace H A.waiting) (hp : Ledger.Paid S x m) :
    Selects G A S x a b m μ R ((L+1)*k) (L+1) := by
  have ha : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨u,w,v,α,β,he,ha',hb',hu,hw⟩ := runs hw ha hb
  rw [← ha',← hb'] at ho ⊢
  obtain ⟨js,bs,hr⟩ := component_split G α w β hw
  have hn := hr.count.trans (Nat.add_le_add_right hl 1)
  exact (route hgo hM hR hg hr.itinerary hr.slots hr.bridges hu he ho hx hp).relax
    (Nat.mul_le_mul_right _ hn) (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ hn)

end Piece

end VASS.Ordinary.Raw.Terminal.Outer
