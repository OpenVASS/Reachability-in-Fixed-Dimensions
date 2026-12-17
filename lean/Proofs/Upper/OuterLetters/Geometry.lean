import Statements.OuterLetters
import Proofs.Upper.FreshSigns.Rank

/-! In eight counters an exceptional terminal part has at most one redundant
coordinate across its waiting and tested sets combined. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

theorem full_on_support (hs : Supported J H) :
    dimension H ≤ J.card ∧
    (dimension H = J.card → ∀ x : Stock d, mask J x ∈ H) := by
  let f : H →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intro _ _; rfl
      map_smul' := by intro _ _; rfl }
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (supported_inj hs x.property y.property (fun i hi => congrFun h ⟨i,hi⟩))
  have he : Module.finrank ℝ (J → ℝ) = J.card := by simp
  refine ⟨(LinearMap.finrank_le_finrank_of_injective hi).trans he.le,?_⟩
  intro hd x
  have hf : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans he.symm)).mp hi
  obtain ⟨y,hy⟩ := hf (fun i => x i.val)
  have hy' : mask J x = y.val := by
    funext i
    rw [mask_apply]
    split_ifs with h
    · exact (congrFun hy ⟨i,h⟩).symm
    exact (hs _ y.property i h).symm
  rw [hy']
  exact y.property

theorem projected_support (H : Space d) (W : Finset (Fin d)) :
    Supported W (H.map (mask W)) := by
  rintro _ ⟨x,_,rfl⟩ i hi
  simp only [mask_apply,if_neg hi]

theorem Late.coordinates (h₀ : Late G H J C P B r k L s h U) (hd : d ≤ r+5) :
    r+1 ≤ C.waiting.card ∧ 3 ≤ (J \ C.waiting).card ∧
    C.waiting.card + (J \ C.waiting).card ≤ r+5 ∧
    ((C.waiting.card = r+1 ∧
      ∀ x : Stock d, ∃ z ∈ cycleSpace G, ∀ i ∈ C.waiting, z i = x i) ∨
    ((J \ C.waiting).card = 3 ∧
      ∀ x : Stock d, mask (J \ C.waiting) x ∈ silentSpace H C.waiting)) := by
  obtain ⟨hw,hw'⟩ := full_on_support (projected_support (cycleSpace G) C.waiting)
  change rankOn (cycleSpace G) C.waiting ≤ C.waiting.card at hw
  rw [h₀.actual] at hw
  obtain ⟨hj,hj'⟩ := full_on_support h₀.support
  rw [h₀.silent] at hj
  have hc : C.waiting.card + (J \ C.waiting).card ≤ r+5 := by
    rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card h₀.waiting]
    exact (Finset.card_le_univ J).trans (by simpa using hd)
  refine ⟨hw,hj,hc,?_⟩
  by_cases he : C.waiting.card = r+1
  · left
    refine ⟨he,?_⟩
    intro x
    obtain ⟨z,hz,hm⟩ := hw' (h₀.actual.trans he.symm) x
    refine ⟨z,hz,?_⟩
    intro i hi
    simpa only [mask_apply,if_pos hi] using congrFun hm i
  right
  have he' : (J \ C.waiting).card = 3 := by omega
  exact ⟨he',hj' (h₀.silent.trans he'.symm)⟩

end VASS.Ordinary.Raw.Terminal.Outer
