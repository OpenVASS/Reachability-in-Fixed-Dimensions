import Statements.PlanarPiece
import Proofs.Upper.PolarResponse.Bound
import Proofs.Upper.VisitSlices.Theorem
import Proofs.Upper.PlanarAsk.Theorem

/-! One call on the entire product word of a planar fragment. The
numerical cost of price computation before storage and the local
iteration cost after storage use separate indices. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y z : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}

theorem polar_intervals : PolarIntervals := by
  obtain ⟨c,hc,hprice⟩ := reuse_prices
  obtain ⟨u,hu,hvisit⟩ := VisitTest.create
  obtain ⟨w,hplan⟩ := planar_ask
  obtain ⟨f,hf⟩ := product_piece_cost w
  obtain ⟨g,hg⟩ := simple_letters
  refine ⟨c,u+f+1,g,?_⟩
  intro d P L r s G K A C H S R p q z hd hP hl hv o hw hs hv' hsp hresp hr hr'
    h₂ hsign hm hlen a b x m hb hword ho hx hp
  let X := selectionCost c 3 1 L
  let U := X + K.length
  let μ := fun v => selectionCost (u+f) r 1 (U+s+v)
  have hx' : L+c ≤ X := selectionCost.ge ..
  have hu' : K.length ≤ U := Nat.le_add_left ..
  have hX : X ≤ U := Nat.le_add_right ..
  have hM (v) : U+s+v+(u+f) ≤ μ v := selectionCost.ge ..
  have test₀ := hvisit K H C U P s r (by omega) (by omega) hu' hv' hsp hw hs hresp hr' hr
  have test : VisitTest K C P μ := Alphabet.relax_test test₀
    (fun _ _ e => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left e _))
    (fun _ => selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl le_rfl)
  have off := (o.lists hb).mp ho
  have hab : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨cs,hcs,hn,hpool⟩ := hword
  obtain ⟨ds,hds,_,he,hi⟩ := hpool.slice hcs le_rfl hab (Nat.lt_succ_self _) off
  have nd : ds.length ≤ cs.length := by simpa only [List.length_map] using hi.length_le
  have bound (v) : pieces d (K.length+1) X (ratio w d P (K.length+1) X) * (4*d+2) ≤ μ v :=
    (hf d P K.length X (U+s+v) (by omega) (by omega) (by omega) (by omega)).trans
      (selectionCost.pad hr le_rfl (Nat.le_add_left f u))
  have len (v) : K.length ≤ μ v := le_trans (by omega) (hM v)
  have upd (v) : BoundUpdates K (μ v) :=
    fun _ e i => (hv' _ e i).trans (le_trans (by omega) (hM v))
  have hds' := nd.trans hn
  rw [←he] at hp ⊢
  have ask := hplan K C H S μ R p q hsp h₂ hsign (show 1 ≤ X by omega)
    (fun D _ => (hprice G K A C hd hP hl hv o D).forget) test hm len upd bound a (b+1) x ds
    hds hds' hx hp
  obtain ⟨i,j,hij,hcov⟩ := ask p q z le_rfl le_rfl
    (le_trans (Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right (hg d P L hd hP) z)) p)
      hlen)
  have ans := o.service hb (hcov a b le_rfl le_rfl hab)
  refine ⟨i,j,hij,ans.relax ?_ le_rfl ?_⟩
  · exact selectionCost.mono (Nat.le_succ _) le_rfl le_rfl le_rfl
  exact selectionCost.product hr (by unfold U at *; omega)

theorem polar_response : PolarResponse := by
  obtain ⟨c,f,g,h⟩ := polar_intervals
  refine ⟨c,f,g,?_⟩
  intro d P L r s G K A C H S R p q z hd hP hl hv o hw hs hv' hslot hsp hresp hr hr'
    h₂ hsign hm hlen a b x m hb ho hx hp
  have hab : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨cs,hcs,hn,hpool⟩ := pool_components hw hv' hslot
  obtain ⟨ds,hds,hpool',_,hi⟩ := hpool.slice hcs (Nat.zero_le _) hab
    (Nat.lt_succ_of_le hb) (.nil hab)
  have nd : ds.length ≤ cs.length := by simpa only [List.length_map] using hi.length_le
  exact h G K A C H S R p q z hd hP hl hv o hw hs hv' hsp hresp hr hr' h₂ hsign hm hlen
    a b x m hb ⟨ds,hds,nd.trans hn,hpool'⟩ ho hx hp

end VASS.Ordinary.Raw.Terminal.Outer
