import Proofs.Upper.ReturnPrices.Bound

namespace VASS.Ordinary.Raw.Terminal

open Matrix Linear.Timeline Travel.Pricing Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}
variable {H M : ℕ} {base : Fin n → Config d}
variable {Y : ℕ} {b₀ : Arc d} {u₀ w₁ : List (Arc d)}
    {ρ : Quote T (Fee d P)}

/-- There are finitely many queries in this plan. Test all the
accepted words of the allowed lengths before seeing the prices. -/
theorem options (S : Positions d n P) (T : Finset (Fin d)) (x y : Stock d)
    (e : N → Timeline.Step n T (Fee d P)) (g : N → List (Arc d)) (M : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (s : U → Timeline.Step n T (Fee d P)),
      (∀ j, (S.job T x y).legal (s j)) ∧
        ∀ k r, r ≤ M → ∀ u, (S.query (e k).time (g k)).substitute r u →
          ∃ j, s j = S.step T (e k).time u := by
  classical
  let choices (k : N) := (words S.graph (M*(g k).length)).toFinset.filter (S.accepts (e k).time)
  let U := Σ k : N, ↥(choices k)
  refine ⟨U,inferInstance,fun j => S.step T (e j.1).time j.2.val,fun j => ?_,?_⟩
  · exact ⟨_,(Finset.mem_filter.mp j.2.property).2,rfl⟩
  intro k r hr u hu
  have h : S.accepts (e k).time u := accepts_iff.mp hu.1
  have hl : u.length ≤ M*(g k).length := hu.length.trans (Nat.mul_le_mul_right _ hr)
  have hm : u ∈ choices k := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (words_mem _ _ _ h.1.trace.subset hl),h⟩
  exact ⟨⟨k,u,hm⟩,rfl⟩

omit [Fintype N] in
theorem map_eq (ρ : Quote T (Fee d P)) (ha : ∀ k, S.accepts (e k).time (g k))
    (he : ∀ k, S.step T (e k).time (g k) = e k) :
    (fun k => readings (S.reverseMap ρ (e k).time) (g k)) = (ρ.reverseChange ∘ e) := by
  funext k
  exact (reverseMap_eq ρ (ha k)).trans (congrArg ρ.reverseChange (he k))

theorem price_floor {F : Account (↥T ⊕ Fee d P)} {t : ℕ}
    (ha : S.accepts l u₀)
    (hp : -(2 * (rateBound d P L : ℝ) * (S.step T l u₀).cost) ≤
      F.rate t ⬝ᵥ ρ.reverseChange (S.step T l u₀)) :
    -((pricedSize d P L : ℝ) * u₀.length) ≤
      F.rate t ⬝ᵥ readings (S.reverseMap ρ l) u₀ := by
  rw [reverseMap_eq ρ ha]
  apply le_trans _ hp
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show 2 * rateBound d P L ≤ pricedSize d P L by unfold pricedSize;omega)

end Retain
end VASS.Ordinary.Raw.Terminal
