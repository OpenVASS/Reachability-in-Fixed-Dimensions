import Statements.MixedOffers
import Proofs.Upper.MixedRoute.Call

/-! The depth test is independent of the later calls. No site list
or small-mark alternative must be carried for an original visit. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Bounds

variable {d P B b M s K : ℕ} {F : Journey d}

theorem original_bound (a : ℕ) : ∃ b, ∀ P B K, B ≤ K →
    elementary a (Head.entry P + (B+(K+1)*B+(K+K))) ≤ elementary b (P+K) := by
  have h := elementary_start (id : ℕ → ℕ)
  have he := (h.add (h.mul h)).add (.const 1)
  have ht := (h.add ((h.add (.const 1)).mul h)).add (h.add h)
  obtain ⟨b,hb⟩ := (he.add ht).elementary a
  refine ⟨b,?_⟩
  intro P B K hBK
  let z := P+K
  have hp : P ≤ z := Nat.le_add_right ..
  have hk : K ≤ z := Nat.le_add_left ..
  have hf := hBK.trans hk
  have hu : Head.entry P ≤ z+z*z+1 :=
    Nat.add_le_add_right (Nat.add_le_add hp (Nat.mul_le_mul hp hp)) _
  have hv := Nat.add_le_add (Nat.add_le_add hf
    (Nat.mul_le_mul (Nat.add_le_add_right hk 1) hf)) (Nat.add_le_add hk hk)
  exact (elementary_mono a (Nat.add_le_add hu hv)).trans (hb z)

theorem originals : Originals := by
  obtain ⟨a,b,hb⟩ := head_progress
  obtain ⟨c,hc⟩ := original_bound b
  refine ⟨a,c,?_⟩
  intro d F P hd hr h
  rcases hb F P hd hr h with early | later
  · exact .inl early
  right
  intro M s K hs hk
  let B := elementary a P
  have hB : B ≤ s := hs
  have hP : P ≤ s := (Nat.le_add_right ..).trans ((elementary_ge a P).trans hB)
  have hcap := hc P B K (hB.trans hk)
  rcases later _ _ K (Head.small_limit _ _) (Head.small_limit _ _) with hi | ⟨n,I,hi,hg⟩
  · have hu : Head.Into F P (elementary b (Head.entry P + (B+(K+1)*B))) := hi
    exact .inl (hu.mono ((elementary_mono b (by omega)).trans hcap))
  by_cases changed : Head.Into F P (elementary c (P+K))
  · exact .inl changed
  refine .inr ⟨[],Nat.zero_le _,by simp,?_⟩
  intro J Y H S _ _ _ _
  refine ⟨1,n,I,History.one F,0,hi.old,hi.proposed Y s H S hs,hi.actual s hs,?_,?_⟩
  · intro b i he
    cases b
    · rw [hi.left] at he
      simpa only [Panel.stock,Panel.left,Bool.false_eq_true,if_false,hi.old] using Head.large he
    · rw [hi.right] at he
      simpa only [Panel.stock,Panel.right,if_true,hi.old] using Head.large he
  · rintro ⟨m,r,y,f,he,hm,_,_,hp,hw⟩
    have hl : F.graph.length ≤ 2^m :=
      hr.1.trans ((hP.trans hm).trans Nat.lt_two_pow_self.le)
    have hu : Head.box d F.graph.length m r ≤ K+K :=
      Nat.add_le_add hp (by simpa only [Nat.add_zero,Nat.mul_one] using hw _ hl)
    exact changed ((hg m r y f he).mono ((elementary_mono b (by omega)).trans hcap))

end VASS.Ordinary.Raw.Terminal.Mixed
