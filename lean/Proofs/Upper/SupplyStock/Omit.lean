import Statements.SupplyStock
import Proofs.Upper.RangeStock.Theorem
import Proofs.Upper.OmitTests.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem Regular.floor (h : Regular T K x cs) (hp : Ledger.Paid T x (moves cs))
    (hk : 1 ≤ K) (hn : cs.length ≤ n) :
    Ledger.Floor T x (moves cs) (mass T x / (K : ℝ)^n) := by
  intro u hu
  have h₁ : (1 : ℝ) ≤ K := by exact_mod_cast hk
  rw [div_le_iff₀' (pow_pos (by linarith) _)]
  exact (h.cuts hk hp hu).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hn)
    (mass_nonneg fun i hi => hp _ hu i hi))

theorem Regular.easy (h : Regular T K x cs) (hp : Ledger.Paid T x (moves cs))
    (hk : 1 ≤ K) (hn : cs.length ≤ n) (ht : T.Nonempty)
    (hb : ∀ C ∈ cs, travel T C.moves ≤ (K*L + requestCost d K n : ℕ) * mass T x) :
    Easy T (pieces d n K L) x cs := by
  have hf := h.floor hp hk hn
  have hm := mass_nonneg (x := x) (T := T) (fun i hi => hp.start hi)
  intro us C vs he
  have he' : C ∈ cs := by simp [he]
  have he'' : moves cs = moves us ++ (C.moves ++ moves vs) := by simp [he]
  rw [he''] at hp hf
  let F := (K*L + requestCost d K n) * K^n
  have hF : travel T C.moves ≤ F * (mass T x / (K : ℝ)^n) := by
    apply (hb _ he').trans
    rw [show F = _*_ from rfl,Nat.cast_mul,Nat.cast_pow,mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hk))]
  have hf' : Ledger.Floor T (x+(moves us).sum) C.moves (mass T x / (K : ℝ)^n) :=
    fun _ hu => hf.last _ (List.prefix_append_of_prefix hu)
  obtain ⟨m,hm',he⟩ := omit_tests.1 _ _ _ _ F ht (by positivity) hp.last.first hf' hF
  have hd : T.card ≤ d := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  exact ⟨m,hm'.trans (Nat.succ_le_succ (Nat.mul_le_mul_right F (Nat.mul_le_mul_left 2 hd))),he⟩

theorem Easy.left (h : Easy T B x (cs++ds)) : Easy T B x cs := by
  intro us C vs he
  exact h us C (vs++ds) (by rw [he,List.append_assoc,List.cons_append])

end Retain
end VASS.Ordinary.Raw.Terminal
