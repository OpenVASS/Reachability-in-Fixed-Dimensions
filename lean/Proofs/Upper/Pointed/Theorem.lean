import Proofs.Upper.Pointed.Ends
import Proofs.Upper.Pointed.Cover
import Proofs.Upper.Pointed.Size
import Proofs.Upper.LineBound.Deep

namespace VASS.Ordinary.Raw.Plane

open Linear.Ordered Linear.Grouping

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem pointed_shallow : PointedShallow := by
  obtain ⟨b,c,hc⟩ := pointed_size
  refine ⟨c,?_⟩
  intro d G w x y B R hB hd hl hv hg hp hw hr hs
  obtain ⟨h₁,h₂,h₃⟩ := hc d B hB hd
  have h : Interior G (2^B+2^B) x w Finset.univ := fun _ _ _ _ _ _ _ _ _ _ => Finset.mem_univ _
  have hh := group (R := R) (hd.trans (Chain.Gap.exp _)) hl hv hg hp hw hr hs h
    (by omega : 0 < B^b+B) (by omega) h₁ h₂
  exact hh.enlarge (by simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using h₃)

open Bits

theorem pointed_allowance (a b : ℕ) : ∃ c, ∀ B : ℕ, 6 ≤ B →
    let X := B^a+B
    X^b + X + B + X^b ≤ B^c := by
  obtain ⟨k,hk⟩ := (Small.power a).add Small.bits
  have h : Small (fun x : Input => (x.bits^a+x.bits)^b) :=
    ⟨k*b,fun x => by rw [pow_mul];exact Nat.pow_le_pow_left (hk x) _⟩
  obtain ⟨c,hc⟩ := ((h.add ((Small.power a).add Small.bits)).add Small.bits).add h
  exact ⟨c,fun B hB => hc ⟨B,0,hB,Nat.zero_le _⟩⟩

theorem pointed_plane : PointedPlane := by
  obtain ⟨a,ha⟩ := deep_path
  obtain ⟨b,hb⟩ := pointed_shallow
  obtain ⟨c,hc⟩ := pointed_allowance a b
  refine ⟨c,?_⟩
  intro d G w x y B R hB hd hl hv hg hp hw hr hf
  let X := B^a+B
  have hX : B ≤ X := Nat.le_add_left ..
  have hu := Chain.Gap.exp_mono hX
  have hlim : X^b + X + B + X^b ≤ B^c := hc B hB
  have shallow {u : List (Arc d)} {z t : Config d}
      (h : Run G z u t) (hr : ReachControl G t.pc z.pc) (hs : Shallow G (2^X) z u) :
      Compact G z t (X^b) R :=
    hb G u z t X R (hB.trans hX) (hd.trans hX) (hl.trans hu)
      (fun _ h i => (hv _ h i).trans hu) hg (hp.mono hu) h hr hs
  rcases first_deep G x w (2^X) with hs|⟨u,v,z,rfl,hn,hu',hs,hz⟩
  · exact (shallow hw hr hs).enlarge (by omega)
  have hv' := hw.cut_unique hu'
  have h₁ := shallow hu' (ReachControl.trans ⟨_,hv'.walk⟩ hr) hs
  obtain ⟨w,e,v,t,g,rfl,hw',ht,he,hf',hv'',hs'⟩ := latest_deep hv' hz hn
  have hr' := hr.trans ⟨_,hu'.walk⟩
  have h₀ : 2^(B^a) ≤ 2^X := Chain.Gap.exp_mono (Nat.le_add_right ..)
  have h₂ := ha G w z t B R hB hd hl hv hg hw'
    (ReachControl.trans ⟨_,(hv'.cut_unique hw').walk⟩ hr') (hf.next hu')
    (fun i h => h₀.trans (hz i h)) (fun i h => h₀.trans (ht i h))
  have he' := Run.single he hf'
  have h₃ : Compact G t g B R :=
    Compact.word he' hd (by omega) hv (by simp only [List.length_singleton,one_mul];exact Chain.Gap.exp_mono (Nat.le_add_left ..))
  have h₄ := shallow hv'' (hr'.trans ⟨_,(hw'.append he').walk⟩) hs'
  exact (((h₁.join h₂).join h₃).join h₄).enlarge
    ((Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (show B^a ≤ X from Nat.le_add_right ..) (X^b)) B) _).trans hlim)

end VASS.Ordinary.Raw.Plane
