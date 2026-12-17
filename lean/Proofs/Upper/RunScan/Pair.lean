import Statements.ScanPair
import Proofs.Upper.RunScan.One
import Proofs.Upper.Return.Short

namespace VASS.Ordinary.Raw.Terminal

open Travel

variable {d l a b n m h s p q L B M D H U : ℕ} {G w u v t : List (Arc d)}
  {x y z : Config d} {J V W : Finset (Fin d)} {R : ℕ → ℕ}


variable {c : List (Chunk d)}

theorem Sweep.thin (h : Sweep G s H U W x w y c) (e : W ⊆ J) : Thin G J x w U := by
  rcases h.last with hx|⟨i,hi,hg⟩
  · exact .inl hx
  exact .inr ⟨i,e hi,hg⟩

theorem Thin.of_back (h : Thin (back G) J y (back w) U) (hw : Run G x w y) :
    Thin G J x w U := by
  rcases h with hx|⟨i,hi,hg⟩
  · exact .inl (by simpa using congrArg back hx)
  exact .inr ⟨i,hi,hg.of_back hw⟩

theorem scan_pair : ScanPair := by
  intro d F J W V R a b n L hw hv hr ha hW hV hx hy U
  rcases Sweep.scan hw hv hr ha hx with ⟨i,hi,e⟩|⟨l,h,u,v,z,c,⟨al,hb,hl⟩,he,hs,ht⟩
  · exact .inl ⟨F.word,[],F.finish,(List.append_nil _).symm,hw,.nil _,
      .inr ⟨i,hW hi,e⟩,.inl rfl⟩
  have hu : R h + L ≤ U := Nat.add_le_add_right (hr.monotone hb) L
  rcases Sweep.scan ht.reverse (reverse_update hv) hr hl
      (fun i hi => (hy i hi).trans (hr.monotone al)) with
      ⟨i,hi,e⟩|⟨p,q,r,t,y,g,⟨lp,qh,hp⟩,eq,hg,hm⟩
  · exact .inl ⟨u,v,z,he,hs.run,ht,hs.thin hW,.inr ⟨i,hV hi,fun _ _ _ e' h =>
      (e.of_back ht _ _ _ e' h).trans hu⟩⟩
  have hs' := hs.relax (hr.monotone lp) (hr.monotone qh) le_rfl
  have hg' := hg.relax le_rfl le_rfl hu
  have hm' : Run F.graph z (back t) y := by simpa only [back_back] using hm.reverse
  have hv' : Run F.graph y (back r) F.finish := by simpa only [back_back] using hg.run.reverse
  have hv'' : Thin F.graph J y (back r) U :=
    Thin.of_back (by simpa only [back_back] using hg'.thin hV) hv'
  have he' : F.word = u ++ back t ++ back r := by
    have ee := congrArg back eq
    rw [back_back,back_append] at ee
    rw [he,ee,List.append_assoc]
  by_cases et : back t = []
  · rw [et,List.append_nil] at he'
    rw [et] at hm'
    cases hm'
    exact .inl ⟨u,_,z,he',hs.run,hv',hs.thin hW,hv''⟩
  · exact .inr ⟨p,q,⟨u,back t,back r,z,y,c,g⟩,⟨al.trans lp,qh.trans hb,hp⟩,
      ⟨he',hs',hm',et,by simpa only [back_back] using hg'⟩,hs.thin hW,hv''⟩

end VASS.Ordinary.Raw.Terminal
