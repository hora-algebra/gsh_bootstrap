module

public import GSH.Mixed.Blocks

@[expose] public section

/-!
Finite recognition of the regular enlargement in §27.2.
Lengths of a passive interior may be arbitrarily large or zero.
No bound on the number of touching intervals is used.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D : Type} {d : Nat}

def slab (L : Nat) (t : Tape α M D d) :=
  ∃ f : Frame α M D d, f.Admissible L ∧ t=f.emit

def slabAt (b : Basis α M D d) (L : Nat) (t : Tape α M D d) :=
  ∃ n, (b.actual n).Admissible L ∧ t=(b.actual n).emit

theorem slab_at (b : Basis α M D d) (L : Nat) : Observable (slabAt b L) := by
  have test : Observable (fun x : Tape α M D d => (∃ n, x=Tape.plain (power b.val.block n)) ∧
      b.val.Admissible 0 ∧ (b.val.kind≠.passive → L≤x.length)) :=
    (repeatable b.val.block).two (Observable.minimum L)
      (fun v y => v ∧ b.val.Admissible 0 ∧ (b.val.kind≠.passive → y))
  apply (Observable.attach b.val.before (Frame.place b.val.terminal ++ [b.val.closing]) test).iff
  intro x
  constructor
  · rintro ⟨_,⟨⟨n,rfl⟩,valid⟩,eq⟩
    refine ⟨n,(b.valid _ _).mpr valid,?_⟩
    rw [eq,←List.append_assoc]
    rfl
  · rintro ⟨n,v,rfl⟩
    refine ⟨_,⟨⟨n,rfl⟩,(b.valid _ _).mp v⟩,?_⟩
    rw [←List.append_assoc]
    rfl

theorem slab_regular (ha : Listed α) (hm : Listed M) (hd : Listed D) (L : Nat) :
    Observable (slab (α:=α) (M:=M) (D:=D) (d:=d) L) := by
  have h : Observable (fun x : Tape α M D d => ∃ b : Basis α M D d, slabAt b L x) :=
    Observable.exists_of (f:=fun x b => slabAt b L x) (Basis.listed d ha hm hd)
      (fun b => slab_at b L)
  apply h.iff
  intro x
  constructor
  · rintro ⟨b,n,v,e⟩; exact ⟨_,v,e⟩
  · rintro ⟨f,v,e⟩; exact ⟨Basis.erase f,f.copies,v,e⟩

def stanza (L : Nat) (x : Tape α M D d) :=
  (∃ a, x=[.letter a]) ∨ slab L x

theorem pieces_stanza (L : Nat) (x : Tape α M D d) :
    Pieces (stanza L) x ↔ Tape.WellFormed L x := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons _ issued _ ih =>
      rcases issued with ⟨a,rfl⟩|⟨_,v,rfl⟩
      · exact .letter a ih
      exact .frame v ih
  · intro h
    induction h with
    | nil => exact .nil
    | letter a _ ih => exact Pieces.join (x:=[.letter a]) (.inl ⟨a,rfl⟩) ih
    | frame t _ ih => exact Pieces.join (.inr ⟨_,t,rfl⟩) ih

theorem syntax_regular (ha : Listed α) (hm : Listed M) (hd : Listed D) (L : Nat) :
    Observable (Tape.WellFormed (α:=α) (M:=M) (D:=D) (d:=d) L) := by
  have letters : Observable (fun x : Tape α M D d => ∃ a, x=[.letter a]) :=
    Observable.exists_of (f:=fun (x : Tape α M D d) a => x=[.letter a]) ha (fun a => Observable.exact_word _)
  exact (letters.two (slab_regular ha hm hd L) Or).pieces.iff (pieces_stanza L)

end
end GSH.Mixed.Cold
