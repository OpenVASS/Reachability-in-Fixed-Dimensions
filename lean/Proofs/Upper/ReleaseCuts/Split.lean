import Proofs.Upper.ReleaseCuts.Next

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}

namespace Portions

theorem grow (h : Portions G B p q x w W U ps) (hle : B ≤ K) :
    Portions G K p q x w W U ps := by
  induction h with
  | nil => exact .nil ..
  | cons hp _ ih => exact .cons (hp.grow hle) ih

theorem inside (h : Portions G B p q x w W U ps) : U ⊆ W := by
  induction h with
  | nil => exact Finset.Subset.refl _
  | cons hp _ ih => exact ih.trans hp.subset

theorem surviving (h : Portions G B p q x w W U ps) (ha : ∀ i ∈ W, x i ≤ B) :
    Travel.Below U x w B := by
  induction h with
  | nil =>
    intro a b he i hi
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
    simpa using ha i hi
  | cons hp hw ih =>
    have ht := ih fun i hi => hp.bound.exit _ (hp.subset hi)
    intro a b he i hi
    rcases List.append_eq_append_iff.mp he with ⟨c,rfl,hc⟩|⟨c,hc,_⟩
    · rw [effect_append,← add_assoc]
      exact ht _ _ hc _ hi
    · exact hp.bound _ _ hc i (hp.subset (hw.inside hi))

open Portion

theorem split (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hr : rankOn (cycleSpace G) W ≤ 2) (hw : Walk G p w q) (hx : Legal W x w)
    (ha : ∀ i ∈ W, x i ≤ A) (hm : W.card ≤ m) :
    ∃ U ps, Portions G ((1+A)*growth d L V^(m+1)) p q x w W U ps ∧
      ps.length + U.card ≤ W.card+1 := by
  induction m using Nat.strong_induction_on generalizing A p w x W with
  | h m ih =>
    let N := (1+A) * Heights.cost d L V + V
    have h₀ : N+1 ≤ (1+A)*growth d L V := increase
    have h₁ : (1+A)*growth d L V ≤ (1+A)*growth d L V^(m+1) :=
      Nat.mul_le_mul_left _ (le_self_pow₀ (growth_pos ..) (Nat.succ_ne_zero _))
    by_cases hc : StrictCover G W p w
    · obtain ⟨u,v,t,r,F,rfl,ht,hs,hp⟩ := Portion.next hl hv hr hw hx ha hc
      have hF := Finset.card_lt_card hs
      have hs' : Legal F (x + effect u) t :=
        fun a b he i hi => (legal_cut hx).2 a b he i (hs.1 hi)
      have hA : ∀ i ∈ F, (x + effect u) i ≤ N :=
        fun i hi => hp.bound.exit i (hs.1 hi)
      obtain ⟨U,ps,hps,hc'⟩ := ih F.card (hF.trans_le hm) ((rankOn_mono _ hs.1).trans hr)
        ht hs' hA le_rfl
      have h₂ : (1+N)*growth d L V^(F.card+1) ≤ (1+A)*growth d L V^(m+1) := by
        rw [Nat.add_comm 1 N,pow_succ _ m,Nat.mul_comm (_^m),← Nat.mul_assoc]
        exact Nat.mul_le_mul h₀ (Nat.pow_le_pow_right (growth_pos ..) (by omega))
      have hp' := hp.grow ((Nat.le_succ N).trans (h₀.trans h₁))
      refine ⟨U,_,.cons hp' (hps.grow h₂),?_⟩
      rw [List.length_cons];omega
    · have hb := Heights.bound hl hv hr hw hx ha hc
      have hp := last hw hx hb
      have hl : (1+A) * Heights.cost d L V ≤ (1+A)*growth d L V^(m+1) :=
        (Nat.le_add_right ..).trans ((Nat.le_succ N).trans (h₀.trans h₁))
      refine ⟨W,[⟨p,q,x,w,W,W,[]⟩],?_,by simp [Nat.add_comm]⟩
      have hh := Portions.cons (hp.grow hl) (.nil ..)
      simpa using hh

end Portions
end VASS.Ordinary.Raw.Terminal
