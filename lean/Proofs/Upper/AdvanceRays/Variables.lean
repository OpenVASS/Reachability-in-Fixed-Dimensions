import Proofs.Upper.AdvanceRays.Form

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}

namespace Ray

theorem column {i : I} (hc : SmallColumns C M) (hv : Conic (C i) v) :
    ∃ n ≤ d, ∃ (F : Form d (Fin n)) (w : Fin n → ℝ), Fits (M+1) F ∧
      (∀ j, 0 ≤ w j) ∧ value F w = v ∧ ∀ z, (∀ j, 0 ≤ z j) → Conic (C i) (value F z) := by
  obtain ⟨n,hn,x,w,hx,hw,he⟩ := few_terms _ _ hv
  choose a ha ha' using fun j => hc i _ (hx j)
  let F : Form d (Fin n) := fun j k => a k j
  have hF (z : Fin n → ℝ) : value F z = ∑ k, z k • x k := by
    ext j
    simp only [value,evaluate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← ha' k,mul_comm]
    rfl
  refine ⟨n,by simpa [Stock,Module.finrank_pi] using hn,F,w,fun j k => ?_,hw,
    (hF w).trans he,?_⟩
  · exact (ha k j).trans (Nat.le_succ _)
  intro z hz
  rw [hF]
  exact ⟨_,inferInstance,x,z,hx,hz,rfl⟩

theorem represent (hc : SmallColumns C M) (hp : Assigned f C cs p) (hx : ∀ i, 0 ≤ x i) :
    ∃ (J : Type) (_ : Fintype J) (A : Form d J) (L : List (Form d J)) (w : J → ℝ),
      Fintype.card J ≤ (cs.length+1)*d ∧ L.length = cs.length ∧
      Fits (M+1) A ∧ (∀ D ∈ L, Fits (M+1) D) ∧
      (∀ j, 0 ≤ w j) ∧ value A w = x ∧ word L w = p ∧
      ∀ z, (∀ j, 0 ≤ z j) → Assigned f C cs (word L z) := by
  induction hp with
  | nil =>
    let A : Form d (Fin d) := fun i j => if j=i then 1 else 0
    refine ⟨Fin d,inferInstance,A,[],x,by simp,rfl,?_,by simp,hx,?_,rfl,fun _ _ => .nil⟩
    · intro i j
      unfold A
      split <;> simp
    ext
    simp [value,evaluate,A]
  | @cons a v cs p hv _ ih =>
    obtain ⟨J,fJ,A,L,z,hJ,hL,ha,hl,hz,he,hw,ht⟩ := ih
    obtain ⟨n,hn,F,w,hf,hw',hv',hc'⟩ := column hc hv
    refine ⟨Fin n ⊕ J,inferInstance,right (Fin n) A,left J F :: L.map (right (Fin n)),
      Sum.elim w z,?_,by simp [hL],right_fits ha _,?_,Sum.rec hw' hz,?_,?_,?_⟩
    · rw [Fintype.card_sum,Fintype.card_fin,List.length_cons,Nat.succ_mul]
      omega
    · intro D hD
      rcases List.mem_cons.mp hD with rfl|hD
      · exact left_fits hf _
      obtain ⟨D',hD',rfl⟩ := List.mem_map.mp hD
      exact right_fits (hl _ hD') _
    · rw [right_value]
      exact he
    · simp only [word,List.map_cons,left_value,Sum.elim_inl,hv',List.map_map,
        Function.comp_def,right_value,Sum.elim_inr]
      rw [← hw]
      rfl
    intro u hu
    rw [show word (left J F :: L.map (right (Fin n))) u =
      value (left J F) u :: word (L.map (right (Fin n))) u from rfl,left_value,right_word]
    exact .cons (hc' _ fun j => hu (.inl j)) (ht _ fun j => hu (.inr j))

end Ray
end VASS.Linear.Ledger
