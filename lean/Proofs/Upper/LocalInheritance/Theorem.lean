import Proofs.Upper.LocalInheritance.Slot

/-! A fixed number of level-three iterations bounds all the
tests in the component route. It is chosen independently of
the inherited coefficient and current rank. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}

theorem inheritance : Inheritance := by
  intro g
  obtain ⟨k,hk⟩ := one_slot g
  have h := RR.start (id : ℕ → ℕ)
  have h₂ := (h.add (.const 1)).mul (h.add (.const 1))
  have h₃ := ((RR.nested h₂ g).add (h₂.elementary k)).add (.const 1)
  obtain ⟨u,hu⟩ := h₂.pair ((h.add (.const 1)).mul h₃)
  refine ⟨u,?_⟩
  intro e f
  obtain ⟨w,hw⟩ := hk e f
  refine ⟨w,?_⟩
  intro r c hr he hc ih rule d L a b X h G A H Z T x m sc V hs hd hb ho hp hz hX
  let M := (L+1)*(L+1)
  let μ := fun t => price w (M+t)
  have hl := Reservation.square_le L
  have hX' := (price.mono he le_rfl).trans hX
  have hm : M ≤ X := (hu L).1.trans hX'
  have hi : (L+1)*(price g M+elementary k M+1) ≤ X := (hu L).2.trans hX'
  have hn : L+1 ≤ X := (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans hm
  have hμ : Monotone μ := fun _ _ h => price.mono le_rfl (Nat.add_le_add_left h _)
  have go (R : ℕ → ℕ) (hR : Monotone R) :
      Z.AtSlot G A V T L c (r-1) μ R (price g M+elementary k M+1) := by
    intro i l y t hslot ho' hp' hz'
    exact hw G A H _ T y t R hr ih rule (scene_mono sc hl) (hs.mono hl) hd hslot ho' hp'
      (hz'.units (le_refl 1) (Nat.succ_pos _)) hR
  exact Reservation.Choice.finish (fun R hR => Reservation.interval (go R hR) hμ hR sc hb ho hp hz)
    (by omega) hi hn (fun t => selectionCost.mono hc (by omega) le_rfl (Nat.add_le_add_right hm t))

theorem from_word : FromWord := by
  intro hw
  obtain ⟨s,hs⟩ := plain_word
  obtain ⟨g,hg⟩ := hw s
  obtain ⟨e₀,b₀,hbase⟩ := base
  obtain ⟨e₁,hplain⟩ := Plain.inheritance s
  obtain ⟨e₂,hres⟩ := inheritance g
  let e := e₀+e₁+e₂
  obtain ⟨u,a₁,hu⟩ := hs e
  obtain ⟨f,a₂,hf⟩ := hg e u
  obtain ⟨b₁,hb₁⟩ := hplain e u
  obtain ⟨b₂,hb₂⟩ := hres e f
  let c := b₀+b₁+b₂+a₁+a₂
  refine ⟨e,c,?_⟩
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact hbase e c (by unfold e;omega) (by unfold c;omega)
  | succ j hj ih =>
    have hr : 3 ≤ j+1 := by omega
    have word : LongAt After (j+1) c u s :=
      hu _ _ hr (by unfold c;omega) ih
    have reserved : WordAt (j+1) c f g := hf _ _ hr (by unfold c;omega) ih word
    exact ⟨hb₁ _ _ hr (by unfold e;omega) (by unfold c;omega) ih.1 word,
      hb₂ _ _ hr (by unfold e;omega) (by unfold c;omega) ih.2 reserved⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

theorem even_from_local_word : EvenFromLocalWord :=
  fun h => even_from_rules (Raw.Terminal.Redemption.Plain.HR.from_word h)

end VASS.Ordinary
