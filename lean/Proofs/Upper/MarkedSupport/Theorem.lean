import Proofs.Upper.MarkedSupport.Region

/-! The four marks yield the TM endpoints, the witness
at payment, and the sponsor for the whole earlier prefix.
Use one outside share and the original, unscaled stocks. -/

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
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}

theorem marked_entry (h : Begins (active V T x B kinds) τ w)
    (hr : Recorded y w) (hy : y-x ∈ V) (hp : ∀ i ∈ T, 0 ≤ y i) :
    mass τ.1 y ≤ B.small τ.2.1 0 ∧
    (∀ i ∈ T \ τ.1, B.high τ.2.1 ≤ y i) ∧ charge V x τ ≤ B.small τ.2.1 0 := by
  obtain ⟨Y,t,rfl,hh⟩ := h
  have h₁ := (mem_active.mp hh).2
  rw [← hr.head] at hy hp ⊢
  exact ⟨h₁.small,h₁.high,h₁.bound hy hp⟩

theorem last_entry (h : Begins (active V T x B kinds) τ v)
    (hr : Recorded y v) (hp : Ledger.Paid T y (moves (trail v)))
    (hh : Roof T y (moves (trail v)) U) :
    mass τ.1 y ≤ B.small τ.2.1 0 ∧
    ∀ i ∈ T \ τ.1, B.high τ.2.1 ≤ y i ∧ y i ≤ U := by
  obtain ⟨Y,t,rfl,he⟩ := h
  have h₁ := (mem_active.mp he).2
  have h₂ : mass T y ≤ U := by simpa using hh [] List.nil_prefix
  refine ⟨by rw [← hr.head];exact h₁.small,fun i hi => ⟨?_,?_⟩⟩
  · rw [← hr.head]
    exact h₁.high i hi
  exact (le_mass (Finset.mem_sdiff.mp hi).1 (fun _ hj => hp.start hj)).trans h₂

theorem marked_support : MarkedSupport := by
  classical
  obtain ⟨c,htm⟩ := packed_support
  refine ⟨c,?_⟩
  intro d P n J N a b G A H Z T x y B U D funds τ gs hs Y t Λ V Z' us w M
    hdata hreg hm hu hb
  obtain ⟨K,W,H₀,hK,hret,hC,hCJ,hW,hB⟩ := hdata.prices
  have he : (gs++us).flatten = w := by simp [us,w]
  obtain ⟨F,E,ts,es,vs,Ω,hf,h₀,h₁,h₂,h₃,hw,hcom,hfull,hrep⟩ :=
    repeated_groups B _ τ gs us Λ y (Finset.card_pos.mpr hdata.nonempty) hm hu hb
      (by rw [he];exact hreg.recorded)
  have hY : Y = F := (List.cons.inj hf).1
  subst F
  rw [he] at h₀ hw
  obtain ⟨hD,hf'⟩ := mem_active.mp h₁
  have he' := (mem_active.mp h₂).2
  obtain ⟨hy,hi,hbound⟩ := marked_entry h₀ hreg.recorded hreg.shift
    (fun _ hi => hreg.paid.start hi)
  obtain ⟨β,hβ,hβ',hc,hδ⟩ := credit_rates (N := N) B Z (charge V x τ) U H₀
    hB hreg.ready.size hC hCJ hW hdata.parts (Nat.le_of_lt_succ τ.2.1.isLt) hf'.pos hbound
  let ys := trail gs.flatten ++ trail (Y::ts) ++ trail (E::es)
  have hew : w = gs.flatten++(Y::ts)++(E::es)++vs := by
    rw [← he,List.flatten_append,hf]
    simp
  have hew' : trail w = ys ++ trail vs := by simp only [hew,ys,trail,List.map_append]
  have hr' := hreg.recorded
  rw [hew] at hr'
  have hv := hreg.visits
  have hpo := hreg.pools
  have hl := hreg.blocks
  have hco := hreg.cones
  have hz := hreg.ready
  have hp := hreg.paid
  have ht := hreg.travel
  have hroof := hreg.roof
  rw [hew'] at hv hpo hl hco hz hp ht hroof hw
  have hlast : mass τ.1 (y+(moves ys).sum) ≤ B.small τ.2.1 0 ∧
      ∀ i ∈ T \ τ.1, M ≤ (y+(moves ys).sum) i ∧ (y+(moves ys).sum) i ≤ U := by
    rw [moves_append] at hp hroof
    apply last_entry h₃ _ hp.last (split_roof hroof).2
    simpa only [ys,trail,List.map_append] using hr'.split.2
  have hshift : Represents V τ.2.2.1 (y-(1:ℝ) • x) := ⟨_,hreg.shift,fun _ _ => by simp⟩
  have hgap : charge V x τ = gap V τ.2.2.1 y := by
    simpa [charge] using (gap_move zero_lt_one hshift).symm
  have hz' : Z'.Ready G A V T y a (b-1) (moves (ys++trail vs)) ((J+1)*(J+1)) := by
    simpa only [Reservation.units,Nat.cast_one] using
      portion_ready hz hdata.parts (le_refl 1) (Nat.succ_pos _)
  obtain ⟨qs,fs,ds,hq,heq,hfs,hds,hv',hprot⟩ :=
    htm (n := n) (ℓ := τ.2.1) G A H Z' B T τ.1 τ.2.2.1 y (trail gs.flatten) (trail ts)
      (trail es) (trail vs) Y.item E.item Ω (charge V x τ) β U H₀
      hdata.space hK (hret _) hv hpo hl hw hdata.nonempty hcom hfull hco hdata.rows
      hz' hp ht hf'.subset hf'.drop (hf'.sector.trans hf'.subset) hgap hf'.pos he'.failure
      hbound hβ hc hB hy hlast.1 (fun i h => ⟨hi i h,hlast.2 i h⟩) hrep
  obtain ⟨i,hleft,hright⟩ := Region.divide (u := gs.flatten) (v := Y::(t++hs.flatten))
    hreg hdata.space
  obtain ⟨rfl,hvalid,_⟩ := hright.visits.bounds
  obtain ⟨A',hvisit,hcap,hout,hcov⟩ := new_sponsor G A V T x B D funds τ Y β gs.flatten
    le_rfl hβ (hB.positive _).le hvalid h₁ hδ hleft.covered
  refine ⟨hD,hf'.drop,β,qs,fs,ds,A',hβ,hβ',hvisit,hcap,hout,
    hleft.reassign hcov,hq,?_,hfs,hds,hv',hprot⟩
  rw [hew']
  exact heq

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
