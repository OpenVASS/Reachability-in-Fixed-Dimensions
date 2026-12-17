import Proofs.Upper.RunScan.Sweep

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


namespace Sweep

theorem scan (hw : Run G x w y) (hv : BoundUpdates G L) (hr : StrictMono R)
    (ha : a + Scan.width d (n + W.card) ≤ b) (hx : ∀ i ∈ W, x.stock i ≤ R a) :
    (∃ i ∈ W, Limited G x w i (R b+L)) ∨
    ∃ l h u v z t, WindowLeft d a b n l h ∧ w = u ++ v ∧
      Sweep G (R l) (R h) (R b+L) W x u z t ∧ Run G z v y := by
  classical
  induction W using Finset.strongInductionOn generalizing x w a b
  rename_i W ih
  by_cases e : W = ∅
  · subst W
    simp only [Finset.card_empty,Nat.add_zero] at ha
    exact .inr ⟨a,b,[],w,x,[],⟨le_rfl,le_rfl,ha⟩,rfl,.nil x,hw⟩
  by_cases hh : ∃ i ∈ W, Reaches (fun i => x.stock i) w i (R b)
  · obtain ⟨u,v,T,rfl,⟨i,hi⟩,hs,hb,he,_⟩ := earliest hh
    obtain ⟨z,hu,hv'⟩ := hw.cut
    obtain ⟨l,h,V,⟨al,hb',hl⟩,hu'⟩ :=
      Chunk.separate hr hu hv ha hx ⟨i,hs hi,he i hi⟩ hb
    have hU := Nat.add_le_add_right (hr.monotone hb') L
    have hz : ∀ j ∈ V, z.stock j ≤ R l := fun j hj =>
      hu'.small j hj u [] z (List.append_nil _).symm hu
    rcases ih V hu'.progress hv' hl hz with ⟨j,hj,hj'⟩|⟨p,q,t,v',g,c,⟨lp,qh,hp⟩,rfl,hg,ht⟩
    · have h' := hu'.progress.1 hj
      exact .inl ⟨j,h',Chunk.join hu (hu'.ceiling j h')
        (fun _ _ _ e w => (hj' _ _ _ e w).trans hU)⟩
    · exact .inr ⟨p,q,u++t,v',g,_,⟨al.trans lp,qh.trans hb',hp⟩,(List.append_assoc ..).symm,
        .cons (hu'.relax (hr.monotone lp) (hr.monotone qh) le_rfl)
          (hg.relax le_rfl le_rfl hU),ht⟩
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr e
  exact .inl ⟨i,hi,Chunk.missed (fun h => hh ⟨i,hi,h⟩)⟩

end Sweep

theorem scan_side : ScanSide :=
  fun _ _ _ _ _ _ _ _ _ _ hw hv hr ha hx => Sweep.scan hw hv hr ha hx

end VASS.Ordinary.Raw.Terminal
