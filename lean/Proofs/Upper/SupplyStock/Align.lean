import Proofs.Upper.SupplyStock.Gain

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem align (h : List.Forall₂ (fun C D : Visit d P =>
    C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter) (bs++us) cs)
    (hv : Visits G A a b (bs++us)) (hg : Visits G A a b cs) :
    ∃ fs gs e, cs = fs++gs ∧ Visits G A a e bs ∧ Visits G A a e fs ∧ Visits G A e b gs ∧
      fs.map Visit.letter = bs.map Visit.letter ∧ gs.map Visit.letter = us.map Visit.letter := by
  induction bs generalizing a cs with
  | nil =>
    refine ⟨[],cs,a,rfl,.nil _,.nil _,hg,rfl,?_⟩
    clear hv hg
    rw [List.nil_append] at h
    induction h with
    | nil => rfl
    | cons he _ ih => simp only [List.map_cons,he.2.2,ih]
  | cons C bs ih =>
    rw [List.cons_append] at h hv
    cases h with
    | @cons _ D _ _ he ht =>
      obtain ⟨rfl,hc,hv⟩ := hv.bounds
      obtain ⟨_,hd,hg⟩ := hg.bounds
      rw [← he.2.1] at hg
      obtain ⟨fs,gs,e,rfl,hb,hf,hg,he',hg'⟩ := ih ht hv hg
      refine ⟨D::fs,gs,e,rfl,.cons hc hb,?_,hg,?_,hg'⟩
      · rw [he.1]
        exact .cons hd (he.2.1 ▸ hf)
      simp only [List.map_cons,he.2.2,he']

theorem same_letters (he : cs.map Visit.letter = ds.map Visit.letter)
    (h : Assigned Visit.letter Letter.generates cs p) :
    Assigned Visit.letter Letter.generates ds p := by
  induction h generalizing ds with
  | nil =>
    have : ds = [] := List.map_eq_nil_iff.mp he.symm
    exact this.symm ▸ List.Forall₂.nil
  | cons hv _ ih =>
    cases ds with
    | nil => simp at he
    | cons D ds =>
      obtain ⟨he₁,he₂⟩ := List.cons.inj he
      exact .cons (he₁ ▸ hv) (ih he₂)

end Retain
end VASS.Ordinary.Raw.Terminal
