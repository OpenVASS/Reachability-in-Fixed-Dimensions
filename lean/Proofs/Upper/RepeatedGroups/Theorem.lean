import Proofs.Upper.RepeatedGroups.Labels

/-! Split the trial suffix after the supply and after
the payment. All three starts are marks of the selected type. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}

private theorem starts (hm : Marked tag τ gs)
    (hb : Greedy.Blocks (gapLabel B τ) Λ k gs) (hk : 0 < k) :
    Begins tag τ gs.flatten := by
  apply begins_group hm
  cases hb with
  | nil => contradiction
  | cons => simp

theorem repeated_groups : RepeatedGroups := by
  intro d P k B tag τ gs hs Λ x hk hm hu hb hr
  obtain ⟨ds,bs,rfl,hds,hbs⟩ := hb.divide
  obtain ⟨es,vs,rfl,hes,hvs⟩ := Greedy.Blocks.divide (a:=1) (b:=1) hbs
  have hd : Marked tag τ ds :=
    fun _ hx => hm _ (List.mem_append_right _ (List.mem_append_left _ hx))
  have he : Marked tag τ es :=
    fun _ hx => hm _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hx)))
  have hv : Marked tag τ vs :=
    fun _ hx => hm _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hx)))
  obtain ⟨F,us,hf,h₁⟩ := starts hd hds hk
  obtain ⟨E,ts,hg,h₂⟩ := starts he hes (by decide)
  refine ⟨F,E,us,ts,vs.flatten,gapLetters Λ,by simp [hf,hg],?_,h₁,h₂,
    starts hv hvs (by decide),gap_uses hu,?_,?_,?_⟩
  · apply begins_group hm
    cases hvs
    simp
  · rw [← hf]
    exact gap_complete hds
  · rw [← hg]
    exact gap_full hes.full
  have hrep := gap_repeated (u := gs.flatten++ds.flatten++es.flatten)
    hu hvs.full (by simp) hr
  simpa only [hf,hg,trail,List.map_append] using hrep

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
