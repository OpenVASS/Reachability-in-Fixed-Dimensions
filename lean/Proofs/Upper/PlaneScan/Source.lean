import Statements.AffineReply
import Statements.PlaneScan
import Proofs.Upper.FreshSigns.Theorem
import Proofs.Upper.MixedPair.Prepare
import Proofs.Upper.OuterLetters.Alphabet
import Proofs.Upper.OuterLetters.End
import Proofs.Upper.ThinBranches.Bridges

/-! The source of each request is determined by the nonoriginal
job. No equality between its physical width and the rank cap
is needed for this step. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer Pair

def Routed {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d)) (C : Chunk d)
    (n L r B : ℕ) :=
  AffineSource G H C n L r ∨
    SmallSpace H (L+L*L) ∧ Level H (L+L*L) C.start.stock ∧
    (∃ a : Stocking d, Linear.Bounded B a ∧ liftMark a ∈ silentSpace H C.waiting ∧
      Available (J \ C.waiting) (liftMark a)) ∧
    (dimension H ≤ 2*r ∨ (dimension H ≤ 2*r+1 ∧ ∃ P, P ≤ n ∧ P ≤ L ∧ Alphabet G P))

def Sources (b : ℕ) : Prop :=
  ∀ {d n L r s h U a : ℕ} (P : Journey d → Prop) (e : Entry) (j : Job d) (A : Middle d),
    d ≤ L → e.Fits L → e.cap ≤ n →
    j.tier ≠ .original → Good true (2*r) a P e L j →
    A.Cut j.visit (j.inlet L) (j.outlet L) s h U →
    let B := elementary b (L+s)
    B < h →
    Low j.visit j.active (j.inlet L) (j.outlet L) B ∨
    (∀ C ∈ A.left, Routed j.visit.graph j.space j.active C n L r B) ∧
    (∀ C ∈ A.right, Routed (back j.visit.graph) j.space j.active C n L r B)

private theorem sweep_sub {d s h U : ℕ} {G w : List (Arc d)}
    {W : Finset (Fin d)} {x y : Config d} {t : List (Chunk d)} {C : Chunk d}
    (hs : Sweep G s h U W x w y t) (hc : C ∈ t) : C.word ⊆ w := by
  induction hs with
  | nil => simp at hc
  | cons _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact fun _ h => List.mem_append_left _ h
    exact fun _ h => List.mem_append_right _ (ih hc h)

theorem routed_sources : ∃ b, Sources b := by
  obtain ⟨b,hb⟩ := fresh_signs
  refine ⟨b,?_⟩
  intro d n L r s h U a P e j A hd he hn ht hj hs B hB
  have short (h₁ : 2*r ≤ dimension j.space) (h₂ : dimension j.space ≤ 2*r+1)
      (hl : j.visit.graph.length ≤ n) (hu : BoundUpdates j.visit.graph n) :
      (∀ C ∈ A.left, Routed j.visit.graph j.space j.active C n L r B) ∧
      (∀ C ∈ A.right, Routed (back j.visit.graph) j.space j.active C n L r B) :=
    ⟨fun _ _ => .inl (.short h₁ h₂ hl hu),
      fun _ _ => .inl (.short h₁ h₂ (by rwa [back_length]) (reverse_update hu))⟩
  have frame (hf : Framed j.visit j.space L)
      (hk : dimension j.space ≤ 2*r ∨ (dimension j.space = 2*r+1 ∧ LocalBound j.visit e.cap)) :
      Low j.visit j.active (j.inlet L) (j.outlet L) B ∨
      (∀ C ∈ A.left, Routed j.visit.graph j.space j.active C n L r B) ∧
      (∀ C ∈ A.right, Routed (back j.visit.graph) j.space j.active C n L r B) := by
    rcases hb j.visit j.space j.active _ _ L s h U A hd hf (active_supported _)
        (j.left L) (j.right L) hs hB with low | low | ⟨hl,hr⟩
    · exact .inl (.inl low)
    · exact .inl (.inr low)
    obtain ⟨hu,hv⟩ := hf.sides hs
    have hsmall := (hf.enlarge (Nat.le_add_right L (L*L))).small
    refine .inr ⟨fun C hc => .inr ⟨hsmall,(level_at hs.left hu C hc).initial,
      hl.signs _ hc,hk.imp_right ?_⟩,fun C hc => .inr ⟨hsmall,(level_at hs.right hv C hc).initial,
      hr.signs _ hc,hk.imp_right ?_⟩⟩
    · exact fun h => ⟨h.1.le,e.cap,hn,he.2.2.2,(letters h.2).1⟩
    exact fun h => ⟨h.1.le,e.cap,hn,he.2.2.2,(letters h.2).2⟩
  have hv := hj.1
  unfold Pair.Valid at hv
  cases g : j.tier with
  | original => exact (ht g).elim
  | framed =>
    simp only [g] at hv
    obtain ⟨_,_,hh,hl,hf|⟨hf,_⟩⟩ := hv
    · exact .inr (short (by omega) hh.le (hf.1.trans hn)
        (fun _ he i => (hf.2.1 _ he i).trans hn))
    exact frame hf (.inr ⟨hh,hl⟩)
  | last =>
    simp only [g] at hv
    obtain ⟨_,_,hh,hkind⟩ := hv
    rcases hkind with hf | hl | hf
    · exact frame hf (.inl hh.le)
    · obtain ⟨hu,hv⟩ := letters hl
      exact .inr ⟨fun _ _ => .inl (.letters e.cap hh hn he.2.2.2 hu),
        fun _ _ => .inl (.letters e.cap hh hn he.2.2.2 hv)⟩
    have hl : A.before ⊆ j.visit.word := by
      rw [hs.split]
      exact fun _ ha => List.mem_append_left _ (List.mem_append_left _ ha)
    have hr : A.rest ⊆ j.visit.word := by
      rw [hs.split]
      exact fun _ ha => List.mem_append_right _ ha
    exact .inr ⟨fun _ hc => .inl (.few e.cap hh hn
      (hf.sub ((sweep_sub hs.left hc).trans hl))),
      fun _ hc => .inl (.few e.cap hh hn
        (hf.reverse.sub ((sweep_sub hs.right hc).trans (back_subset hr))))⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
