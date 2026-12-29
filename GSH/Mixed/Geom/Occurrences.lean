module

public import GSH.Mixed.Geom.Outputs

@[expose] public section

/-! Output spacing and exact positions, including the suffix
against which the next-delimiter truncation is performed. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Avoider
variable {α M D D' : Type} {d L : Nat}
  {t u v r r' : Tape α M D d} {x z : Int} {k k' : Kind} {j j' : Fin (3*d+1)} {y y' : D}

namespace Frame
@[simp] theorem width_interior (f : Frame α M D d) :
    Tape.width f.interior = f.writing.length := by simp only [Tape.width,letters_interior]

@[simp] theorem width_emit (f : Frame α M D d) :
    Tape.width f.emit = f.writing.length := by simp only [Tape.width,letters_emit]

theorem finished (f : Frame α M D d) :
    Tape.Finished f.emit f.writing.length f.kind f.endTrim f.payload [] :=
  ⟨f.interior,rfl,f.width_interior⟩

end Frame

namespace Tape
variable {f : Frame α M D d}

theorem Finished.emit (a : Finished f.emit x k j y r) :
    x=f.writing.length ∧ k=f.kind ∧ j=f.endTrim ∧ y=f.payload ∧ r=[] := by
  rw [Frame.emit] at a
  rcases a.split with ⟨_,h,_⟩|h
  · exact (NoExit.interior f h).elim
  obtain ⟨u,e,pos⟩ := h
  rcases List.singleton_eq_append_iff.mp e with ⟨rfl,e⟩|⟨_,e⟩
  · obtain ⟨ev,rfl⟩ := List.cons.inj e
    unfold Frame.closing at ev
    obtain ⟨rfl,rfl,rfl⟩ := Symbol.output.inj ev
    rw [width_empty,Frame.width_interior] at pos
    exact ⟨by omega,rfl,rfl,rfl,rfl⟩
  · contradiction

structure Display (L : Nat) (t : Tape α M D d) (x : Int) (k : Kind) (j : Fin (3*d+1))
    (y : D) (r : Tape α M D d) where
  pre : Tape α M D d
  frame : Frame α M D d
  eq : t=pre ++ frame.emit ++ r
  place : x=width pre + frame.writing.length
  kind : k=frame.kind
  trim : j=frame.endTrim
  data : y=frame.payload
  valid : frame.Admissible L
  prefix_ok : WellFormed L pre
  suffix_ok : WellFormed L r

theorem Finished.display (a : Finished t x k j y r) (h : WellFormed L t) :
    Nonempty (Display L t x k j y r) := by
  induction h generalizing x with
  | nil => exact (NoExit.nil a).elim
  | @letter c t h ih =>
    change Finished ([.letter c]++t) _ _ _ _ _ at a
    rcases a.split with ⟨_,h,_⟩|b
    · exact (NoExit.single rfl h).elim
    obtain ⟨z⟩ := ih b
    refine ⟨.mk (.letter c :: z.pre) z.frame ?_ ?_ z.kind z.trim z.data z.valid
      (.letter c z.prefix_ok) z.suffix_ok⟩
    · exact congrArg (List.cons (.letter c)) z.eq
    · have := z.place
      simp only [width_letter,width_empty] at *
      omega
  | @frame f t valid rest ih =>
    rcases a.split with ⟨_,h,e⟩|b
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.emit
      rw [List.nil_append] at e
      subst r
      exact ⟨.mk [] f (by simp) (by simp) rfl rfl rfl valid .nil rest⟩
    obtain ⟨z⟩ := ih b
    refine ⟨.mk (f.emit ++ z.pre) z.frame ?_ ?_ z.kind z.trim z.data z.valid
      (.frame valid z.prefix_ok) z.suffix_ok⟩
    · simpa only [List.append_assoc] using congrArg (f.emit ++ ·) z.eq
    · have := z.place
      rw [width_append]
      omega

theorem Finished.active_after (a : Finished t x k j y r) (h : WellFormed L t)
    (active : k ≠ .passive) : (L:Int) ≤ x := by
  obtain ⟨z⟩ := a.display h
  have active' : z.frame.kind ≠ .passive := z.kind ▸ active
  have := (z.valid.pure active').1
  have := z.place
  have := nonneg z.pre
  omega

theorem Finished.trichotomy (a : Finished t x k j y r) (b : Finished t z k' j' y' r')
    (h : WellFormed L t) (active : k ≠ .passive) (active' : k' ≠ .passive) :
    z+L ≤ x ∨ (z=x ∧ k'=k ∧ j'=j ∧ y'=y ∧ r'=r) ∨ x+L ≤ z := by
  obtain ⟨d⟩ := a.display h
  have activeF : d.frame.kind ≠ .passive := d.kind ▸ active
  have l := (d.valid.pure activeF).1
  have xpos := d.place
  have loc := b
  rw [d.eq] at loc
  rcases loc.split with ⟨s,q,rfl⟩ | q
  · rcases q.split with ⟨_,a,_⟩|a
    · have := a.bounds
      exact Or.inl (by omega)
    · obtain ⟨c,e,u,v,rfl⟩ := a.emit
      exact Or.inr (Or.inl ⟨by omega,e.trans d.kind.symm,u.trans d.trim.symm,
        v.trans d.data.symm,rfl⟩)
  · have := q.active_after d.suffix_ok active'
    rw [width_append,Frame.width_emit] at this
    exact Or.inr (Or.inr (by omega))

theorem Finished.apart (a : Finished t x k j y r) (b : Finished t z k' j' y' r')
    (h : WellFormed L t) (active : k ≠ .passive) (active' : k' ≠ .passive)
    (lt : x<z) : x+L ≤ z := by
  rcases a.trichotomy b h active active' with e|⟨e,_⟩|e <;> omega

theorem Finished.same (a : Finished t x k j y r) (b : Finished t z k' j' y' r')
    (h : WellFormed L t) (active : k ≠ .passive) (active' : k' ≠ .passive)
    (before : x<z+L) (after : z<x+L) :
    z=x ∧ k'=k ∧ j'=j ∧ y'=y ∧ r'=r := by
  rcases a.trichotomy b h active active' with e|e|e
  · omega
  · exact e
  · omega

def Active (t : Tape α M D d) (x : Int) : Prop :=
  ∃ k j y r, Finished t x k j y r ∧ k ≠ .passive

theorem Finished.active (a : Finished t x k j y r) (status : k ≠ .passive) :
    Active t x := ⟨_,_,_,_,a,status⟩

theorem Active.apart (a : Active t x) (b : Active t z) (h : WellFormed L t)
    (lt : x<z) : x+L ≤ z := by
  obtain ⟨_,_,_,_,a,m⟩ := a
  obtain ⟨_,_,_,_,b,n⟩ := b
  exact a.apart b h m n lt

theorem Active.bounds (a : Active t x) : 0 ≤ x ∧ x ≤ width t := by
  obtain ⟨_,_,_,_,a,_⟩ := a
  exact a.bounds

theorem Active.before (a : Active t x) (h : WellFormed L t) : (L:Int) ≤ x := by
  obtain ⟨_,_,_,_,a,s⟩ := a
  exact a.active_after h s

end Tape
end GSH.Mixed.Geom
