import Statements.ScannedPanel
import Proofs.Upper.MiddleList.Theorem
import Proofs.Upper.FirstPanel.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}
  {js : List (Journey d)} {bs : List (Arc d)}

open Travel

variable {I : Type} {R : I → Site d} {E s₀ h a Y : ℕ} {V W₀ : Finset (Fin d)}
  {u₀ v₀ : List (Slice d)} {c : ℕ → Row d}

namespace Track


def pcs (T : Track d l) (k : Fin (l+1)) := (T.point k).pc

def Chosen (T : Track d l) (G : List (Arc d)) (J : Finset (Fin d)) (M D : ℕ) (C : Spine d l r) :=
  MiddleBasis G J T.visit T.pcs T.step M D C

theorem Realizes.steps (ht : T.Realizes G x w y H P) (k : Fin l) :
    Run G (T.point k.castSucc) (T.step k) (T.point k.succ) := by
  rw [← ht.start]
  exact ((ht.run k).mono (ht.sub k)).append (ht.cross k)

theorem Realizes.data (ht : T.Realizes F.graph x w y H P) (hd : d ≤ L)
    (hp : P ≤ L) (hl : l ≤ L+1) (hf : Used F L) (hj : Supported J H) :
    MiddleData F.graph J T.visit T.pcs T.step (L+1) := by
  have h := hf.enlarge (Nat.le_succ _)
  exact ⟨hd.trans (Nat.le_succ _),hl,h.length,h.updates,by rw [ht.space];exact hj,
    ht.sub,fun k => (ht.length k).trans (hp.trans (Nat.le_succ _)),ht.strong,
    fun k => by rw [ht.start];rfl,fun k => (ht.steps k).walk⟩

theorem Chosen.entries (h : T.Chosen G J M D C) (ht : T.Realizes G x w y H P) :
    Fits (P*P) C.matrix := by
  rintro i ⟨k,j⟩
  change (effect (C.cycle k j) i).natAbs ≤ P*P
  rcases h.valid.cycles k j with he|he
  · simp [he]
  rw [h.graph] at he
  obtain ⟨p,hp⟩ := he.1
  exact (effect_bound hp.subset i P (fun _ ha => ht.updates k _ ha i)).trans
    (Nat.mul_le_mul_right _ (he.length_le.trans (ht.length k)))

theorem Chosen.period (h : T.Chosen G J M D C) (ht : T.Realizes G x w y H P) :
    D ≤ minorSize d (P*P) := by
  have hb : MinorBound C.matrix (minorSize d (P*P)) := by
    simpa only [Fintype.card_fin] using entry_minors _ _ (h.entries ht)
  obtain ⟨n,b,f,_,_,rfl,_⟩ := h.basis
  exact hb n b f

theorem Chosen.balance (h : T.Chosen G J M D C) (ht : T.Realizes G x w y H P) (i : Fin d) :
    (D : ℤ) ∣ (y.stock i : ℤ) - x.stock i - ∑ k, effect (C.path k) i := by
  have hsum : ∑ k, effect (T.step k) i = (y.stock i : ℤ) - x.stock i := by
    have he (k : Fin l) : effect (T.step k) i =
        ((T.point k.succ).stock i : ℤ) - (T.point k.castSucc).stock i := by
      rw [(ht.steps k).effect_eq];omega
    simp only [he]
    rw [← ht.first,← ht.last]
    exact Spine.telescoping (fun k => (T.point k).stock i)
  rw [← hsum,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => h.residue k i

end Track
end VASS.Ordinary.Raw.Terminal
