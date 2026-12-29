module

public import GSH.Mixed.Spot

@[expose] public section

/-!
Recognizing frames by delimiters, literal repetition, and
the first subsequent active output.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D : Type} {d L : Nat}

theorem Probe.exists_of {I : Type} (i : Listed I)
    {p : Tape α M D d → Nat → I → Prop} (h : ∀ a, Probe (fun t n => p t n a)) :
    Probe (fun t n => ∃ a, p t n a) :=
  (families (a:=p) i h).map (fun g => ∃ a, g a)

theorem Arc.exists_of {I : Type} (i : Listed I)
    {p : Tape α M D d → Nat → Nat → I → Prop} (h : ∀ a, Arc (fun t n m => p t n m a)) :
    Arc (fun t n m => ∃ a, p t n m a) :=
  (families (v:=p) i h).map (fun g => ∃ a, g a)

theorem Probe.pair {p : Tape α M D d → Nat → Prop}
    (h : Probe p) : Arc (fun t i j => ∃ m, i<m ∧ m<j ∧ p t m) := by
  apply ((Arc.positive.two (Arc.right h) And).between Arc.positive).iff
  intro t i j _ _
  constructor
  · rintro ⟨k,_,_,⟨a,b⟩,c⟩;exact ⟨k,a,c,b⟩
  · rintro ⟨k,a,c,b⟩;exact ⟨k,by omega,by omega,⟨a,b⟩,c⟩

namespace Spot
variable (a : Basis α M D d)

def Whole (L : Nat) (a : Basis α M D d) (t : Tape α M D d) :=
  a.val.kind≠.passive ∧ slabAt a L t

theorem whole (L : Nat) : Observable (Whole L a) :=
  (slab_at a L).map (fun p => a.val.kind≠.passive ∧ p)

theorem origin (a : Basis α M D d) (n : Nat) : Basis.erase (a.actual n)=a := by
  cases a with
  | mk f h =>
    apply Subtype.ext
    dsimp only [Basis.erase,Basis.actual]
    rw [←h]

theorem starts (L : Nat) : Probe (Begins L a) := by
  have p := (whole a L).plus (Observable.fixed True)
  apply (Probe.gap (Bilateral.right p)).iff
  intro t i
  constructor
  · rintro ⟨u,_,rfl,q,_,v,rfl,⟨m,n,h,rfl⟩,_⟩
    exact ⟨_,u,a.actual n,v,⟨(List.append_assoc _ _ _).symm,m,h⟩,
      Int.ofNat_inj.mp q,rfl,origin _ _⟩

  · rintro ⟨j,u,f,v,⟨e,m,n⟩,rfl,rfl,rfl⟩
    exact ⟨u,_,e.trans (List.append_assoc _ _ _),rfl,f.emit,v,rfl,⟨m,f.copies,n,rfl⟩,trivial⟩

theorem ends (L : Nat) : Probe (Ends L a) := by
  have p := (Observable.fixed True).plus (whole a L)
  apply (Probe.gap (Bilateral.left p)).iff
  intro t i
  constructor
  · rintro ⟨_,v,rfl,q,u,_,rfl,_,⟨m,n,h,rfl⟩⟩
    have e : headAt (u++(a.actual n).emit)=i := Int.ofNat_inj.mp q
    rw [head_advance] at e
    exact ⟨_,u,a.actual n,v,⟨rfl,m,h⟩,rfl,by simpa only
      [endAt,headAt,Frame.letters_emit] using e,origin _ _⟩
  · rintro ⟨j,u,f,v,⟨e,m,n⟩,rfl,rfl,rfl⟩
    exact ⟨_,v,e,by simp [width,endAt,headAt],u,f.emit,rfl,trivial,m,f.copies,n,rfl⟩

theorem active (ha : Listed α) (hm : Listed M) (hd : Listed D) (L : Nat) :
    Probe (Output (α:=α) (M:=M) (D:=D) (d:=d) L) :=
  Probe.exists_of (p:=fun t j a => Ends L a t j) (Basis.listed d ha hm hd)
    (fun a => ends a L)

theorem witness (ha : Listed α) (hm : Listed M) (hd : Listed D) (pos : 0<L) :
    Arc (fun t i j => Spot L t i j a) := by
  have q := active (d:=d) ha hm hd L
  apply ((Arc.left (starts a L)).two
    ((Arc.right (ends a L)).two (Arc.positive.two q.pair (fun x y => x ∧ ¬y)) And) And).iff
  intro _ _ _ _ _
  exact (first pos).symm

end Spot
end
end GSH.Mixed.Cold

