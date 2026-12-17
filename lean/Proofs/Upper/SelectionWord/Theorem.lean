import Proofs.Upper.SelectionWord.License

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}


open Budget

theorem WordCut.cost : ∃ a, ∀ d L B U, d ≤ L → L ≤ B →
    let M := routeCap d L B
    let N := storedSize d L B
    M + (d+1)*(N+1) + 1 + (N+1) ≤ elementary a B ∧
    (d+1)*routeError d L B U + residual d N L U * L + routeError d L B U ≤
      elementary a (max B U) := by
  obtain ⟨b,hb⟩ := Placed.cost_ceiling
  have e : Bounds.Within (elementaryFamily (id : ℕ → ℕ)) (elementary b) :=
    ⟨b,fun _ => le_rfl⟩
  obtain ⟨c,hc⟩ := ((e.add e).add e).add (.const 1)
  refine ⟨c,?_⟩
  intro d L B U hd hL M N
  obtain ⟨h₁,h₂⟩ := hb d L B U hd hL
  have triple (X) : elementary b X + elementary b X + elementary b X + 1 ≤
      elementary c X := hc X
  have h₃ : N+1 ≤ (d+1)*(N+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₄ : routeError d L B U ≤ (d+1)*routeError d L B U :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₅ : residual d N L U * L ≤ routeError d L B U :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
  constructor
  · apply le_trans _ (triple B)
    change M + (d+1)*(N+1) ≤ _ at h₁
    omega
  · apply le_trans _ (triple (max B U))
    omega

theorem selection_word : SelectionWord := by
  obtain ⟨c,hc⟩ := selection_visits
  obtain ⟨b,hb⟩ := WordCut.cost
  refine ⟨c+b+2,?_⟩
  intro d G H A L s h U r B T hd hl hv hg ha hr ht h M E
  obtain ⟨u,v,J,F,he,hu,hj,hf,hB,hR,hh⟩ := h
  let X := selectionCost c r 1 (L+s+B)
  have hX : L ≤ X := (show L ≤ L+s+B+c by omega).trans (selectionCost.ge ..)
  let N := storedSize d L X
  have hN : L ≤ N := Nat.le_mul_of_pos_right _ (pow_pos (Store.positive _) _)
  obtain ⟨K,ps,hp,hn,_,_⟩ := hc G H A.waiting F _ _ _ L s B r hd hl hv hg hf hu ha.entry hB hr hR
  have hcard : A.waiting.card ≤ d := by simpa using Finset.card_le_univ A.waiting
  have hn' : ps.length ≤ d+1 := by omega
  have hrun := hu.append hj.word
  obtain ⟨z,hz,hv'⟩ := (show Run G A.start ((u ++ J.word) ++ v) A.finish from he ▸ ha.run).cut
  rw [hz.unique hrun] at hv'
  have hU := ha.below
  rw [he] at hU
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := hp.place hu rfl rfl (Finset.Subset.refl _)
    (Placement.init (Placement.init hU)) hl hv
  obtain ⟨Y,hy,hg',hy',hy'',hY⟩ := WordCut.exit_pool hj hl hv hN
    (Placement.next (Placement.init hU) hu)
  obtain ⟨m,hm,hm',hm''⟩ := pool_route G A.waiting ∅ _ _ _ L X U hl hv hv'
    (Finset.empty_subset _) (by simp [Travel.Below]) (Placement.next hU hrun)
  obtain ⟨h₁,h₂⟩ := hb d L X U hd hX
  have h₁' := h₁.trans (selectionCost.compose hr le_rfl le_rfl)
  have h₃ : max X U ≤ selectionCost c r 1 (L+s+B+U) :=
    max_le (selectionCost.mono le_rfl le_rfl le_rfl (Nat.le_add_right ..))
      ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..)))
  have h₂' := (h₂.trans (elementary_mono b h₃)).trans (selectionCost.compose hr le_rfl le_rfl)
  have hr' : routeCap d L X ≤ M := by unfold M;omega
  have hs : L + visitCap d N L ≤ M := le_trans (Nat.add_le_add_right (Nat.le_add_right L (N+1)) _) hr'
  refine ⟨l ++ Y::m, WordCut.license ha ht he hp hj hv' hh (hl₁.increase hr')
    (hy.increase hs) hg' hy' hy'' (hm.increase hr'),?_,?_⟩
  · have : l.length ≤ (d+1)*(storedSize d L X+1) := hl₂.trans (Nat.mul_le_mul_right _ hn')
    rw [List.length_append,List.length_cons]
    unfold M
    omega
  · rw [he, List.append_assoc]
    apply (hl₃.append (hY.append hm'')).enlarge
    rw [← Nat.add_assoc]
    exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hn') _) _).trans h₂'

end VASS.Ordinary.Raw.Terminal
