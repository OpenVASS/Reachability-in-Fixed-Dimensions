import Proofs.Upper.Depth.Track
import Proofs.Upper.Search

/-! The ignored counters are not reset when a projected prefix is
restored. They pay at most V per edge out of their entry stocks. -/

namespace VASS.Ordinary.Depth

variable {d V T M : ℕ} {G : List (Arc d)} {Q : Finset ℕ} {S : Finset (Fin d)}
    {x y : Config d} {w : List (Arc d)} {p r : View S}

theorem fire {a : Arc d} (h : Step G S T p a r) (hb : DataBound G Q V)
    (hp : view S x = p) (he : ∀ i ∉ S, M+V ≤ x.stock i) :
    ∃ y, a.Fires x y ∧ view S y = r ∧ ∀ i ∉ S, M ≤ y.stock i := by
  subst p
  have hu (i : Fin d) (hi : i ∉ S) : (M : ℤ) ≤ x.stock i + a.change i := by
    have := he i hi
    have := (hb _ h.1).2 i
    omega
  have hs (i : S) : (r.2 i : ℤ) = x.stock i + a.change i := h.2.2.2.2 i
  have hn (i) : 0 ≤ (x.stock i : ℤ) + a.change i := by
    by_cases hi : i ∈ S
    · rw [← hs ⟨i,hi⟩]
      exact Int.natCast_nonneg _
    · exact (Int.natCast_nonneg _).trans (hu i hi)
  let y : Config d := ⟨a.dst,fun i => ((x.stock i : ℤ) + a.change i).toNat⟩
  have hf : a.Fires x y := ⟨h.2.1,rfl,fun i => Int.toNat_of_nonneg (hn i)⟩
  refine ⟨y,hf,Prod.ext h.2.2.1.symm (funext fun i =>
    Int.ofNat_inj.mp ((hf.2.2 i).trans (hs i).symm)),fun i hi => ?_⟩
  have e := hu i hi
  rw [← hf.2.2 i] at e
  exact_mod_cast e

theorem lift (h : Trace (Step G S T) p w r) (hb : DataBound G Q V)
    (hp : view S x = p) (he : ∀ i ∉ S, M+V*w.length ≤ x.stock i) :
    ∃ y, Run G x w y ∧ view S y = r ∧ ∀ i ∉ S, M ≤ y.stock i := by
  induction h generalizing x with
  | nil => exact ⟨_,.nil _,hp,by simpa using he⟩
  | @cons p q r a w hs _ ih =>
    have ha (i) (hi : i ∉ S) : M+V*w.length+V ≤ x.stock i := by
      simpa only [List.length_cons,Nat.mul_succ,← Nat.add_assoc] using he i hi
    obtain ⟨y,hf,hq,hy⟩ := fire hs hb hp ha
    obtain ⟨z,hz,hr,he⟩ := ih hq hy
    exact ⟨z,.cons hs.1 hf hz,hr,he⟩

theorem agree {x y : Config d} (h : view S x = view S y) :
    x.pc = y.pc ∧ ∀ i ∈ S, x.stock i = y.stock i :=
  ⟨congrArg Prod.fst h,fun i hi => congrArg (fun p => p.2 ⟨i,hi⟩) h⟩

theorem restrict {S' : Finset (Fin d)} (h : view S x = view S y) (hs : S' ⊆ S) :
    view S' x = view S' y :=
  Prod.ext (agree h).1 (funext fun i => (agree h).2 i (hs i.property))

end VASS.Ordinary.Depth
