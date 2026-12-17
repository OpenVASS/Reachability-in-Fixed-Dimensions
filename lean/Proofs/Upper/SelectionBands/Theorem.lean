import Proofs.Upper.SelectionBands.Step

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d r k p q a b L U B N V E X Y h n c z : ℕ} {Z : ScanTask d}
    {R : ℕ → ℕ} {A : Middle d} {I : Type} [Fintype I] {Zs : I → ScanTask d}

open ScanTask Function Budget

theorem ScanTask.Valid.enlarge (h : Z.Valid L X) (he : X ≤ Y) : Z.Valid L Y :=
  { h with first := fun i hi => (h.first i hi).trans he
           last := fun i hi => (h.last i hi).trans he }

theorem selection_bands : SelectionBands := by
  intro c z
  obtain ⟨b,hb⟩ := ScanTask.batch
  obtain ⟨a,ha⟩ := allowance_step b c z
  refine ⟨a,?_⟩
  intro I fi d Z L X n r k hd hl hn hr hk hv hZ N
  let R (i : ℕ) := (F r)^[a*k*i] (X+a)
  have hx (i) : X+a ≤ R i := grow ..
  have hL (i) : L ≤ R i := hl.trans ((Nat.le_add_right ..).trans (hx i))
  have h (i) := ha L r k (R i) hr hk (hL i) ((Nat.le_add_left ..).trans (hx i))
  have he (i) : R (i+1) = (F r)^[a*k] (R i) := by
    unfold R
    rw [Nat.mul_succ,Nat.add_comm _ (a*k),iterate_add_apply]
  have hR : StrictMono R := strictMono_nat_of_lt_succ fun i => (h i).1.trans_eq (he i).symm
  let m := batchLength d (Fintype.card I)
  let U := R m + L
  have hE : selectionCost b r k (L+U+U) ≤ N :=
    (h m).2.1.trans ((he m).ge.trans (hR.monotone hn))
  have hU : U ≤ N := by
    have := selectionCost.ge b r k (L+U+U)
    omega
  have h₀ : X ≤ R 0 := (Nat.le_add_right ..).trans (hx 0)
  rcases hb Z L r k R hd hR hr hk (fun i => (hv i).enlarge h₀) hZ with ⟨i,h'⟩|⟨x,h',ho⟩
  · exact .inl ⟨i,h'.enlarge hU⟩
  obtain ⟨M,hm,hz,hs,hk'⟩ := (h x).2.2
  let s := Mixed.size L M
  let K := elementary c s
  have hm' : M ≤ s := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hK : s ≤ K := (Nat.le_add_right ..).trans (elementary_ge c s)
  have hK' : K ≤ R (x+1) := hk'.trans (he x).ge
  have hN := hK'.trans (hR.monotone (show x+1 ≤ n from Nat.le_trans h' (Nat.le_of_succ_le hn)))
  exact .inr ⟨M,(elementary_mono z (h₀.trans (hR.monotone (Nat.zero_le _)))).trans hz,
    hm',hK,hN,fun i => ((ho i).relax hm hK' hs hE).enlarge hU⟩

theorem rank_bands : RankBands := by
  intro c z
  obtain ⟨a,ha⟩ := selection_bands c z
  refine ⟨a,?_⟩
  intro I fi d Z L X n r k hd hl hn hr hk hv hZ
  exact ha Z L X n r k hd hl hn hr hk hv (fun i _ _ => (hZ i).selectable _ _)

end VASS.Ordinary.Raw.Terminal
