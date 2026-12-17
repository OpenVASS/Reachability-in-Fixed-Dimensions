import Statements.Variation
import Proofs.Upper.LinearMargin.Extra

namespace VASS.Ordinary.Raw.Reward.Range

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

open Linear Local

theorem flexible {P : Sheet d} {n : Fin P.count → ℕ} {X Y : Stocking d}
    (hd : d ≤ N) (hc : P.count ≤ N) (hf : Fits (2^N) P.column)
    (ho : ∀ i, (P.offset i).natAbs ≤ 2^(R+N))
    (hx : Bounded (2^(R+N)) P.start) (hy : Bounded (2^(R+N)) P.finish)
    (he : P.Equations X Y n) :
    (code P X Y n).Local X Y N R := by
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩
  · change Fintype.card (Vars P) ≤ _
    simp only [Vars,Fintype.card_sum,Fintype.card_fin]
    omega
  · change Fintype.card (Rows d) + d ≤ _
    simp only [Rows,Fintype.card_sum,Fintype.card_fin]
    omega
  · change Fits _ (matrix P)
    rintro (i|i|i) ((j|j)|(j|j)|j) <;>
      simp only [matrix,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg,Pi.zero_apply] <;>
      first | exact one_fits _ _ (Nat.pow_pos (by decide)) | exact Nat.zero_le _ | exact hf _ _
  · intro j
    dsimp only [code]
    rw [exact_data he]
    rcases j with i|i|i
    · rw [rhs,Int.natAbs_natCast];exact hx i
    · rw [rhs,Int.natAbs_natCast];exact hy i
    · exact ho i

def fixed (J : Journey d) (B : ℕ) : Sheet d :=
  ⟨0,0,effect J.word,fun i => min (J.start.stock i) B,0,∅,∅⟩

theorem moved (hw : Run G x w y) (h : Variation w B) {a e : Stocking d}
    (ha : ∀ i, min (x.stock i) B ≤ a i)
    (he : ∀ i, (e i : ℤ) = a i + effect w i) :
    Run G (atStock x a) w (atStock y e) := by
  have hl : Legal Finset.univ (stocks (atStock x a)) w := by
    intro u v hu i _
    have hg := actual hw (S := Finset.univ) (fun _ _ => rfl) u v hu i (Finset.mem_univ _)
    have := ha i
    have := h u v hu i
    unfold stocks at hg
    change 0 ≤ (a i : ℤ) + effect u i
    omega
  obtain ⟨z,hz,hz'⟩ := Travel.execute (z := atStock x a) hw.walk rfl hl
  have hstock : z.stock = e := by
    funext i
    apply Int.ofNat_inj.mp
    rw [hz.effect_eq,he];rfl
  have hc : z = atStock y e := by
    change Config.mk z.pc z.stock = Config.mk y.pc e
    rw [hz',hstock]
  exact hc ▸ hz

theorem fixed_model : FixedModel := by
  intro d J N R _ hd hw h
  let P := fixed J (2^(R+N))
  have he : P.Equations J.start.stock J.finish.stock 0 := by
    intro i
    exact ⟨min_le_left ..,Nat.zero_le _,by simpa [P,fixed,Linear.read] using hw.effect_eq i⟩
  have hA := flexible (R := R) hd (show P.count ≤ N from Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun i => h J.word [] (by simp) i)
    (fun _ => min_le_right ..) (fun _ => Nat.zero_le _) he
  refine ⟨_,hA,?_⟩
  intro v hv _
  have hh := Local.extract he hv
  refine ⟨J.word,moved hw h (fun i => (hh i).1) ?_⟩
  intro i
  change ((Local.right v i : ℤ) = Local.left v i + effect J.word i)
  simpa [P,fixed,Linear.read] using (hh i).2.2

end VASS.Ordinary.Raw.Reward.Range
