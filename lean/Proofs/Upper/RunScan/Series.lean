import Statements.RunBand
import Proofs.Upper.RunScan.Pair

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


variable {F : Journey d} {A : Middle d} {s' H' U' : ℕ}

theorem Middle.Cut.relax (h : A.Cut F W V s H U) (hs : s ≤ s') (hh : H' ≤ H) (hu : U ≤ U') :
    A.Cut F W V s' H' U' :=
  ⟨h.split,h.left.relax hs hh hu,h.run,h.nonempty,h.right.relax hs hh hu⟩

theorem Middle.Cut.before_run (h : A.Cut F W V s H U) :
    Run F.graph F.start A.before A.first := h.left.run

theorem Middle.Cut.rest_run (h : A.Cut F W V s H U) :
    Run F.graph A.last A.rest F.finish := by simpa using h.right.run.reverse

theorem Thin.enlarge (h : Thin G J x w U) (hu : U ≤ U') : Thin G J x w U' := by
  rcases h with e|⟨i,hi,hg⟩
  · exact .inl e
  exact .inr ⟨i,hi,fun _ _ _ he hr => (hg _ _ _ he hr).trans hu⟩

theorem Divided.enlarge (h : Divided F J U) (hu : U ≤ U') : Divided F J U' := by
  obtain ⟨u,v,z,e,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨u,v,z,e,h₁,h₂,h₃.enlarge hu,h₄.enlarge hu⟩

namespace Series

variable {I : Type} {f : I → Journey d} {j w₁ w₂ : I → Finset (Fin d)}

def Succeeds (F : Journey d) (J W V : Finset (Fin d)) (s H U : ℕ) :=
  ∃ A, Middle.Cut A F W V s H U ∧ Thin F.graph J F.start A.before U ∧ Thin F.graph J A.last A.rest U

theorem Succeeds.relax (h : Succeeds F J W V s H U)
    (hs : s ≤ s') (hh : H' ≤ H) (hu : U ≤ U') :
    Succeeds F J W V s' H' U' := by
  obtain ⟨A,hc,hl,hr⟩ := h
  exact ⟨A,hc.relax hs hh hu,hl.enlarge hu,hr.enlarge hu⟩

theorem scan_all (P : Finset I) (hr : StrictMono R)
    (hw : ∀ i, Run (f i).graph (f i).start (f i).word (f i).finish ∧ BoundUpdates (f i).graph L)
    (hj : ∀ i, w₁ i ⊆ j i ∧ w₂ i ⊆ j i)
    (hx : ∀ i, ∀ k ∈ w₁ i, (f i).start.stock k ≤ R 0)
    (hy : ∀ i, ∀ k ∈ w₂ i, (f i).finish.stock k ≤ R 0)
    (ha : a + bandLength d P.card ≤ b) :
    (∃ i, Divided (f i) (j i) (R b+L)) ∨
    ∃ l, a ≤ l ∧ l < b ∧ ∀ i ∈ P, Succeeds (f i) (j i) (w₁ i) (w₂ i) (R l) (R (l+1)) (R b+L) := by
  classical
  induction P using Finset.induction_on generalizing a b with
  | empty =>
    have := Scan.width_pos d ((d+d)*(∅ : Finset I).card)
    unfold bandLength at ha
    exact .inr ⟨a,le_rfl,by omega,by simp⟩
  | @insert i P hi ih =>
    have h₁ : (w₁ i).card ≤ d := by simpa using Finset.card_le_univ (w₁ i)
    have h₂ : (w₂ i).card ≤ d := by simpa using Finset.card_le_univ (w₂ i)
    have he : a + Scan.width d ((d+d)*P.card+(w₂ i).card+(w₁ i).card) ≤ b := by
      rw [Finset.card_insert_of_notMem hi,bandLength,Nat.mul_succ] at ha
      exact le_trans (Nat.add_le_add_left (Scan.width_mono _ (by omega)) _) ha
    have hr₀ := hr.monotone (Nat.zero_le a)
    rcases scan_pair _ _ _ _ _ _ _ _ _ (hw i).1 (hw i).2 hr he (hj i).1 (hj i).2
        (fun _ hk => (hx i _ hk).trans hr₀) (fun _ hk => (hy i _ hk).trans hr₀) with
        h|⟨p,q,A,⟨e,hq,hg⟩,hc,ht⟩
    · exact .inl ⟨i,h⟩
    have hU := Nat.add_le_add_right (hr.monotone hq) L
    rcases ih (a := p) (b := q) hg with ⟨k,hk⟩|⟨l,hl,hl',h⟩
    · exact .inl ⟨k,hk.enlarge hU⟩
    refine .inr ⟨l,e.trans hl,hl'.trans_le hq,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact ⟨A,hc.relax (hr.monotone hl) (hr.monotone hl') le_rfl,ht⟩
    exact (h k hk).relax le_rfl le_rfl hU

end Series

theorem run_band : RunBand := by
  intro I _ d F J W V R L hr hw hj hx hy b U
  rcases Series.scan_all (Finset.univ : Finset I) hr hw hj hx hy
    (a := 0) (b := b) (by simp [b]) with h|⟨l,_,hl,h⟩
  · exact .inl h
  exact .inr ⟨l,hl,fun i => h i (Finset.mem_univ i)⟩

end VASS.Ordinary.Raw.Terminal
