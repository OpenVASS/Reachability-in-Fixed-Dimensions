import Proofs.Upper.Base.Power

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

open Travel Bounds

theorem plain_of (hs : shape J.graph J.start.pc J.finish.pc b u c v)
    (hv : BoundUpdates J.graph b) (hb : dataSize b ≤ B)
    (hw : Run J.graph J.start (u ++ copies c (n+1) ++ v) J.finish) :
    (form J.start J.finish u c v b).Plain J B := by
  refine ⟨form_size hs hv hb,⟨_,holds hw b⟩,?_⟩
  intro x y k N ht he hk
  refine ⟨_,?_,extra hs hb ht (hk (0 : Fin 1))⟩
  change Fin 1 → ℕ at k
  apply run_of (x := atStock J.start x) (y := atStock J.finish y) (follow hs (k 0 + 1))
  · intro j
    have h := (he j).2.2
    rw [add_assoc,balance] at h
    exact h
  apply interpolate (Y := stocks (atStock J.finish y))
  · obtain ⟨hl,p,hu,hc,_⟩ := hs
    apply relax (hu.append hc).subset _ hv (first_guard hw) (fun i => (he i).1)
    rw [List.length_append];omega
  · obtain ⟨hl,p,_,hc,hv'⟩ := hs
    apply relax (hv'.reverse.append hc.reverse).subset _ (reverse_update hv)
      (last_guard hw) (fun i => (he i).2.1)
    rw [List.length_append,back_length,back_length];omega
  · intro j
    have h := (he j).2.2
    rw [add_assoc,balance] at h
    exact h

theorem power_plain (hs : shape J.graph J.start.pc J.finish.pc b u c v)
    (hv : BoundUpdates J.graph b) (hb : dataSize b ≤ B)
    (hw : Run J.graph J.start (u ++ copies c n ++ v) J.finish) :
    ∃ P, Sheet.Plain P J B := by
  cases n with
  | zero =>
    obtain ⟨hl,p,hu,_,hv'⟩ := hs
    have hs' : shape J.graph J.start.pc J.finish.pc b u [] v :=
      ⟨by simp only [List.length_nil];omega,p,hu,.nil _,hv'⟩
    exact ⟨_,plain_of (n := 0) hs' hv hb (by simpa [copies_succ] using hw)⟩
  | succ n => exact ⟨_,plain_of hs hv hb hw⟩

theorem plain_one : PlainBase 1 := by
  obtain ⟨a,ha⟩ := single_power
  have h := (elementary_start (id : ℕ → ℕ)).elementary a
  have h₂ := (Within.const 2).mul h
  have ht : Within (elementaryFamily id) (fun L => dataSize (elementary a L)) :=
    ((Within.const 1).add h₂).add (h₂.mul h)
  obtain ⟨b,hb⟩ := ht
  refine ⟨b,?_⟩
  rintro d J L hd ⟨hl,hv,hs,hw,hg⟩ hr
  obtain ⟨u,c,v,n,h₁,h₂⟩ := ha J L hd hl hv hs hw hg hr
  have he := (Nat.le_add_right L a).trans (elementary_ge a L)
  exact power_plain h₁ (fun _ h i => (hv _ h i).trans he) (hb L) h₂

end VASS.Ordinary.Raw.Line
