import Proofs.Upper.SelectionPart.Cost
import Proofs.Upper.Accounting.Uniform

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r k X Y s h U E : ℕ} {G w u v t : List (Arc d)}
    {W J S : Finset (Fin d)} {x : Row d} {H : Space d} {C : Chunk d}

open Budget Function

theorem Placed.cost_ceiling : ∃ a, ∀ d L B U, d ≤ L → L ≤ B →
    routeCap d L B + (d+1)*(storedSize d L B+1) ≤ elementary a B ∧
    (d+1)*routeError d L B U ≤ elementary a (max B U) := by
  let m (x : Data) := max x.size x.low
  let n (x : Data) := max (m x) x.high
  have aux (f : Data → ℕ) (hf : ∀ x, m x ≤ f x) := by
    have e := elementary_start f
    have hl : Bounds.Within (elementaryFamily f) Data.size :=
      e.lower fun x => (le_max_left ..).trans (hf x)
    have hd : Bounds.Within (elementaryFamily f) Data.dim := hl.lower fun x => x.le
    have ht : Bounds.Within (elementaryFamily f) Data.low :=
      e.lower fun x => (le_max_right ..).trans (hf x)
    exact And.intro hd (And.intro hl ht)
  obtain ⟨hd,hl,ht⟩ := aux m (fun _ => le_rfl)
  obtain ⟨a,ha⟩ := siteBound hd hl ht
  obtain ⟨hd',hl',ht'⟩ := aux n (fun _ => le_max_left ..)
  have hu : Bounds.Within (elementaryFamily n) Data.high :=
    (elementary_start n).lower fun _ => le_max_right ..
  obtain ⟨b,hb⟩ := costBound hd' hl' ht' hu
  refine ⟨a+b,fun d L B U hd hL => ?_⟩
  have h₁ : routeCap d L B + (d+1)*(storedSize d L B+1) ≤ elementary a (max L B) :=
    ha ⟨d,L,B,U,hd⟩
  have h₂ : (d+1)*routeError d L B U ≤ elementary b (max (max L B) U) :=
    hb ⟨d,L,B,U,hd⟩
  rw [max_eq_right hL] at h₁ h₂
  exact ⟨h₁.trans (elementary_index (by omega) _),h₂.trans (elementary_index (by omega) _)⟩

theorem WithinCuts.select (hs : C.Good G s h U) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hB : WithinCuts G C.waiting C.start.pc C.finish.pc (marking C.start) C.word B)
    (hc : routeCap d L B + (d+1)*(storedSize d L B+1) ≤ M)
    (he : (d+1)*routeError d L B U ≤ E) :
    ∃ t, Selected G Finset.univ C M E t := by
  obtain ⟨K,ps,hp,hn,_,_⟩ := hB
  obtain ⟨t,ht,ht',he'⟩ := hp.place hs.run rfl rfl (Finset.Subset.refl _) hs.below hl hv
  have hw : C.waiting.card ≤ d := by simpa using Finset.card_le_univ C.waiting
  have hn' : ps.length ≤ d+1 := by omega
  have h₁ : routeCap d L B ≤ M := (Nat.le_add_right ..).trans hc
  have h₂ := ht'.trans ((Nat.mul_le_mul_right _ hn').trans ((Nat.le_add_left ..).trans hc))
  have h₃ := he'.enlarge ((Nat.mul_le_mul_right _ hn').trans he)
  exact ⟨t,h₃.select hs.run ⟨B,K,ps,hp,ht.increase h₁⟩ h₂⟩

end VASS.Ordinary.Raw.Terminal
