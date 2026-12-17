import Proofs.Upper.HighTravel.Meter

/-! The earlier vector is multiplied by one plus the entire remaining
slope. This covers later losses on newly gained sites. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {f g₁ g₂ : Row d}


theorem Direction.pay (h : Direction G S U x M) (e : Direction G (S \ U) I y K)
    (hi' : I ⊆ S) :
    Direction G S (U ∪ I) ((1+K) • x + y) (M*(1+K)+K) := by
  have hp (i) (hi : i ∈ U) : 0 < ((1+K) • x + y) i := by
    rw [Pi.add_apply,scale_read]
    have := le_mul_of_one_le_right (Int.natCast_nonneg (1+K)) (show 1 ≤ x i from h.gain i hi)
    have := e.norm i
    omega
  have hn (i) (hi : i ∈ S) : 0 ≤ ((1+K) • x) i := by
    rw [scale_read]
    exact mul_nonneg (Int.natCast_nonneg _) (h.sign i hi)
  refine ⟨.add (.scale _ h.origin) e.origin,?_,?_,?_⟩
  · intro i
    rw [Pi.add_apply,scale_read,Nat.mul_comm M]
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.norm _)) (e.norm _)
  · intro i hi
    by_cases ht : i ∈ U
    · exact (hp i ht).le
    · exact add_nonneg (hn i hi) (e.sign i (Finset.mem_sdiff.mpr ⟨hi,ht⟩))
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hp i hi
    · exact add_pos_of_nonneg_of_pos (hn i (hi' hi)) (e.gain i hi)

theorem Supply.direction (h : Supply G p (S \ U) U cs) (he : effort cs.flatten ≤ M) :
    Direction G S U (effect cs.flatten) M := by
  refine ⟨h.generated,fun i => (effect_effort _ _).trans he,?_,h.2⟩
  intro i hi
  by_cases ht : i ∈ U
  · exact (h.2 i ht).le
  · exact (h.zero i (Finset.mem_sdiff.mpr ⟨hi,ht⟩)).ge

theorem High.prepend (h : High G p q (S \ U) I x T K A)
    (hi : I ⊆ S \ U) (hu : U ⊆ S)
    (hl : G.length ≤ L) (hv : BoundUpdates G V) (hs : Supply G p (S \ U) U cs)
    (hm : 0 < M) (he : effort cs.flatten ≤ M) (hn : (1+K)*T < 2^n) :
    High G p q S (U ∪ I) ((1+K) • effect cs.flatten + x) T (M*(1+K)+K)
      ((M+roundCost L V cs.length M n)+A) := by
  refine ⟨(hs.direction he).pay h.direction (hi.trans Finset.sdiff_subset),?_,?_⟩
  · intro i hi
    obtain ⟨hs',hn'⟩ := Finset.mem_sdiff.mp hi
    have hx := Finset.mem_sdiff.mpr ⟨hs',fun ht => hn' (Finset.mem_union_left I ht)⟩
    have hy := Finset.mem_sdiff.mpr ⟨hx,fun ht => hn' (Finset.mem_union_right U ht)⟩
    rw [Pi.add_apply,scale_read,hs.zero _ hx,h.quiet _ hy,mul_zero,add_zero]
  intro R hr
  let D := roundCost L V cs.length M n
  obtain ⟨v,hv',hb,ht⟩ := h.travel R hr
  obtain ⟨w,hw,hp,hw',hf⟩ := prescribed G p L V M n ((1+K)*R) _ _ cs hl hv hs hm he
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hr) hn)
  rw [Finset.sdiff_union_of_subset hu] at hp
  have hw'' : Meter (effect cs.flatten) w ((1+K)*R) M D :=
    ⟨by rw [Nat.mul_comm M];exact hw',hf⟩
  have hv'' : Protected S (K*R+A) v := protected_effort ht.price
  have hlegal : Protected S (M+D+A) (w ++ v) := by
    apply Legal.append (hp.mono (show M+D ≤ M+D+A by omega))
    intro u t e i hi'
    change 0 ≤ (↑(M+D+A) + effect w i) + effect u i
    by_cases h₀ : i ∈ U
    · have h₁ : (((1+K)*R : ℕ) : ℤ) ≤ D + effect w i := hw.gain (hs.2 _ h₀)
      rw [Nat.add_mul,Nat.one_mul] at h₁
      have h₂ : 0 ≤ (↑(K*R+A) : ℤ) + effect u i := hv'' u t e i hi'
      omega
    · have hi'' := Finset.mem_sdiff.mpr ⟨hi',h₀⟩
      have h₁ : 0 ≤ (D : ℤ) + effect w i := hw.reset (hs.zero _ hi'')
      have h₂ : 0 ≤ (A : ℤ) + effect u i := hb u t e i hi''
      omega
  exact ⟨_,hw.walk.append hv',hlegal,(hw''.scale.join ht).mono le_rfl (by unfold D;omega)⟩

end VASS.Ordinary.Travel
