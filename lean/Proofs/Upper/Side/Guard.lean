import Statements.Side
import Proofs.Upper.PeakPart.Tickets

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d D S P R W T Q H K C r E p q : ℕ} {G w : List (Arc d)}
    {J U : Finset (Fin d)} {a b x : Row d} {u z : Stocking d}
    {k : Stage d} {s : List (Stage d)} {X : Type} {h : X → ℕ}

structure Credit (J U : Finset (Fin d)) (b a x : Row d) (T E : ℕ) : Prop where
  floor : ∀ i ∈ J, 0 ≤ x i
  wait : ∀ i ∈ U, b i ≤ x i
  free : ∀ i ∈ J \ U, (T : ℤ)*a i ≤ x i + E

namespace Stage

theorem Tests.lower (ht : k.Tests J C a s) (hc : W ≤ C) {i : Fin d}
    (hi : i ∈ J \ k.part.waiting) :
    Lower k.moves k.part.stops i (1+(↑(W*k.request) : ℤ)-a i) := by
  intro u v e
  have he := ht i hi u v e
  have h : k.request ≤ bill (k::s) := by simp [bill]
  have := Nat.mul_le_mul hc h
  omega

theorem guard (ht : k.Tests J C a s) (hc : W ≤ C)
    (hw : k.part.Realized G S Q T D W k.request k.dir k.moves w)
    (hx : Credit J k.part.waiting b a x T E)
    (hb : ∀ i ∈ k.part.waiting, k.part.old i ≤ b i)
    (he : E + Q*S^4 ≤ T) : Legal J x w := by
  intro u v e i hi
  by_cases h : i ∈ k.part.waiting
  · exact (hw.meets.legal u v e i h).trans (add_le_add ((hb _ h).trans (hx.wait i h)) le_rfl)
  · have hj := mem_sdiff.mpr ⟨hi,h⟩
    have hu := hw.guard u v e i _ (ht.lower hc hj)
    have h₁ := hx.free i hj
    have eq : (T : ℤ)*(1+(↑(W*k.request) : ℤ)-a i) =
        (T : ℤ) + ↑(W*(T*k.request)) - (T : ℤ)*a i := by
      push_cast
      ring
    rw [eq] at hu
    omega

theorem settle (ht : k.Tests J C a s) (hc : W ≤ C)
    (hw : k.part.Realized G S Q T D W k.request k.dir k.moves w)
    (hx : Credit J k.part.waiting b a x T E)
    (hb : ∀ i ∈ k.part.waiting, k.part.old i ≤ b i)
    (hi : k.part.activate ⊆ k.part.waiting)
    (hd : k.Selected G H S Q T W) (he : E + Q*S^4 ≤ T) :
    Credit J k.remaining k.part.target (k.next C a) (x+effect w) T (E+Q*S^4) := by
  have hl := guard ht hc hw hx hb he
  refine ⟨fun i hj => hl.finish i hj,fun i hj => ?_,fun i hj => ?_⟩
  · have h := (mem_sdiff.mp hj).1
    exact (hw.meets.small i h).trans (add_le_add ((hb _ h).trans (hx.wait i h)) le_rfl)
  · obtain ⟨hj,h⟩ := mem_sdiff.mp hj
    by_cases ha : i ∈ k.part.activate
    · have e := (hw.meets.large i ha).trans
        (add_le_add ((hb _ (hi ha)).trans (hx.wait i (hi ha))) le_rfl)
      rw [next,if_pos ha,Pi.add_apply,← Nat.cast_mul]
      omega
    · have h' : i ∉ k.part.waiting := fun e => h (mem_sdiff.mpr ⟨e,ha⟩)
      have hx' := hx.free i (mem_sdiff.mpr ⟨hj,h'⟩)
      have hu := hw.error i
      have hd' := hd.1.norm i
      have hm : -((W : ℤ) * ↑(T*k.request)) ≤ (T : ℤ)*((k.request : ℤ)*k.dir i) := by
        have hm := mul_le_mul_of_nonneg_left (show -(W : ℤ) ≤ k.dir i by omega)
          (Int.natCast_nonneg (T*k.request))
        rw [mul_neg,mul_comm _ (W : ℤ),Nat.cast_mul,mul_assoc] at hm
        exact hm
      have hm' : (T : ℤ)*movement k.moves k.part.stops i ≤
          effect w i + ↑(Q*S^4) + (W : ℤ)*↑(T*k.request) := by
        rw [Part.gain,mul_add] at hu
        omega
      have hg : (W : ℤ)*↑(T*k.request) ≤ (T : ℤ)*↑(C*k.request) := by
        rw [← Nat.cast_mul,← Nat.cast_mul,Nat.mul_left_comm T]
        exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ hc)
      rw [next,if_neg ha,mul_sub,mul_add,Pi.add_apply]
      omega

end Stage
end VASS.Ordinary.Raw.Terminal
