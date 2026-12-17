import Proofs.Upper.LastSupply.Chain

/-! Use the original graph cap for an unframed side and propagate a
frame otherwise. The control space may grow with the failed height,
but the old component or bridge cap stays fixed. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Linear Linear.Ordered Linear.Grouping Bounds Outer

variable {d r b L K N P M R E U l n m q : ℕ} {F Z : Journey d} {H : Space d} {s t : Chain d}
  {G w : List (Arc d)} {x y z : Config d} {A : Middle d} {T : Track d l} {I : Panel d l q}
  {f : Fin l → Row d} {a : Fin l → Fin q → ℕ}

theorem side_piece :
    ∃ a, ∀ {d r L U P : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    d ≤ L → P ≤ L → Used F L → cycleSpace F.graph ≤ H → dimension H = r+1 → Responsive J H →
    (Chain.Ready P (.visit F) ∨ Framed F H L ∧ Positive H) →
    ∀ {x w y}, Subpiece F x w y → Thin F.graph J x w U →
      Piece r P (L + elementary a (L+U)) 1 F.graph x y := by
  obtain ⟨c,hc⟩ := thin_branches
  obtain ⟨b,hb⟩ := thin_store
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨a,ha⟩ := ((e.add (.const 1)).mul ((e.add e).elementary c)).pair (e.elementary b)
  refine ⟨a,?_⟩
  intro d r L U P F H J hd hp hf hs hh hj hk x w y h ht
  rcases hk with ho | ⟨hF,_⟩
  · obtain ⟨s,hl,hr,he⟩ := hc F H J x w y ho hs hh hj h ht
    have hcost : (U+1)*elementary c (d+P) ≤ elementary a (L+U) :=
      (Nat.mul_le_mul (by change U+1 ≤ L+U+1;omega)
        (elementary_mono c (by change d+P ≤ L+U+(L+U);omega))).trans (ha _).1
    exact ⟨s,hl.enlarge (Nat.add_le_add hp hcost),hr,he.le⟩
  obtain ⟨s,hl,hr⟩ := (hb F J H L U hd hf hs hj).1 x w y h ht
  obtain ⟨hu,hm,_⟩ := Outer.child hl hF ((ha _).2.trans (Nat.le_add_left _ L))
  exact ⟨s,hu.lastReady hh,hr,hm⟩

theorem trim_framed {C : Finset (Stock d)} {D : ℕ → Finset (Space d)}
    (hC : SpanCatalogue d P C D) (hh : dimension H = r+1)
    (ht : Outer.Replacement F.graph F.start F.finish H K n
      (C.card.choose (dimension H - 1) + 4) s)
    (hn : n ≤ N) (hk : K ≤ N) : TrimAt r F P N := by
  have hc := ht.high.trans (Outer.count_le hC H)
  rw [hh,Nat.add_sub_cancel] at hc
  exact ⟨s,(ht.ready.lastReady hh).enlarge hk,ht.represents,
    hc.trans (Nat.le_add_left ..),ht.leaves.trans hn⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
