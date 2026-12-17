import Proofs.Upper.ScanHeights.Step

namespace VASS.Ordinary.Raw.Terminal

open Bounds Function Linear Linear.Ordered Linear.Grouping

variable {d k r X Y L M B E U h n : ℕ} {Z : ScanTask d}

open ScanTask

theorem scan_heights : ScanHeights := by
  refine ⟨batch_length,?_⟩
  intro c z
  obtain ⟨a,b,h⟩ := scan_batch
  obtain ⟨v,hv⟩ := bound_step a b c z
  refine ⟨v,?_⟩
  intro I fi d Z L X n hd hl hn hz hh N
  let R (i : ℕ) := (elementary v)^[i] X
  let m := batchLength d (Fintype.card I)
  let U := R m + L
  have he (i) : R (i+1) = elementary v (R i) := iterate_succ_apply' ..
  have hr : StrictMono R := strictMono_nat_of_lt_succ (fun i => by
    rw [he]
    exact (hv 0 _ (Nat.zero_le _)).1)
  have hx (i) : X ≤ R i := hr.monotone (Nat.zero_le i)
  have hL (i) := hl.trans (hx i)
  have hE : elementary b (L+U) ≤ N := by
    have h' : elementary v (R m) ≤ N := (he m).ge.trans (hr.monotone hn)
    exact (hv _ _ (hL m)).2.2.trans h'
  have hU : U ≤ N := by
    have := elementary_ge b (L+U)
    omega
  rcases h Z L R hd hr hz hh with ⟨i,h'⟩ | ⟨x,h',ho⟩
  · exact .inl ⟨i,h'.enlarge hU⟩
  let M := capacity a z (R x)
  let s := Mixed.size L M
  let K := elementary c s
  obtain ⟨h₁,h₂,h₃⟩ := capacity_bound a z (hx x) (hL x)
  have hs : M ≤ s := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hk : s ≤ K := (Nat.le_add_right ..).trans (elementary_ge c s)
  have hh' : K ≤ R (x+1) := (hv _ _ (hL x)).2.1.trans (he x).ge
  have hN := hh'.trans (hr.monotone (show x+1 ≤ n from Nat.le_trans h' (Nat.le_of_succ_le hn)))
  exact .inr ⟨M,h₁,hs,hk,hN,fun i => ((ho i).relax h₂ hh' h₃ hE).enlarge hU⟩

end VASS.Ordinary.Raw.Terminal
