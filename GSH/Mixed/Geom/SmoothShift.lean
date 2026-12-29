module

public import GSH.Mixed.Geom.SmoothInterval

@[expose] public section

/-! Agreement is invariant under passage to the suffix
after a completed common episode. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}

open GSH.Mixed.Cold

variable {l p t₀ u₀ : Tape α M D d}

theorem Calm.shift (q : Calm d h x t₀) (n : Nat) :
    Calm d (n+h) (n+x) t₀ := by
  have := q.length
  refine ⟨by omega,fun i _ => q.clear _ (by omega),?_⟩
  intro _ _ _ _ _ fin
  obtain ⟨_,active⟩ := q.exits fin
  exact ⟨by omega,fun h => by have := active h;omega⟩

theorem Calm.strip (q : Calm d h x (p++t₀)) :
    Calm d 0 (x-(h+headAt p)) t₀ := by
  have := q.length
  rw [head_advance] at this
  refine ⟨by omega,fun i _ touch => q.clear _ (by omega) (touch.right _),?_⟩
  intro _ _ _ _ _ fin
  obtain ⟨_,active⟩ := q.exits (fin.prepend p)
  have := fin.bounds
  unfold width headAt at *
  exact ⟨by omega,fun h => by have := active h;omega⟩

theorem Smooth.prepend (prf : Smooth a t₀ u₀ x) (l : Tape α M D d) :
    Smooth a (l++t₀) (l++u₀) (headAt l+x) := by
  obtain ⟨p,v,w,rfl,rfl,q,q',same⟩ := prf
  refine ⟨l++p,v,w,(List.append_assoc ..).symm,(List.append_assoc ..).symm,
    by rw [head_advance];exact q.shift _,by rw [head_advance];exact q'.shift _,?_⟩
  intro i lo hi
  rw [head_advance] at lo
  have early : (letters l).length≤i := by change headAt l≤i;omega
  have read := same (i-headAt l) (by omega) (by omega)
  unfold line at *
  rw [letters_append l _,letters_append l _,Int.toNat_natCast,List.getElem?_append_right early,
    List.getElem?_append_right early]
  rw [Int.toNat_natCast] at read
  exact read

theorem Smooth.strip (prf : Smooth a (l++t₀) (l++u₀) x) :
    Smooth a t₀ u₀ (x-headAt l) := by
  have label : ∀ i, i<x-headAt l → line a (letters t₀) i=line a (letters u₀) i := by
    intro i hi
    have r := prf.literal (i:=headAt l+i) (by omega)
    unfold line at *
    rw [letters_append,letters_append,Int.toNat_natCast,headAt,List.getElem?_append_right
      (Nat.le_add_right _ _),List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at r
    rw [Int.toNat_natCast]
    exact r
  obtain ⟨p,v,w,e,f,q,q',_⟩ := prf
  rcases List.append_eq_append_iff.mp e with ⟨r,rfl,rfl⟩|⟨r,rfl,rfl⟩
  · rw [List.append_assoc] at f
    have eq := List.append_cancel_left f
    rw [head_advance] at q q'
    have adjust {v : Tape α M D d} (a : Calm d (headAt l+headAt r) x v) :
        Calm d (headAt r) (x-headAt l) v := by
      have := a.length
      refine ⟨by omega, fun _ _ => a.clear _ (by omega),?_⟩
      intro _ _ _ _ _ fin
      obtain ⟨_,active⟩ := a.exits fin
      have := fin.bounds
      exact ⟨by omega,fun h => by have := active h;omega⟩
    exact ⟨r,v,w,rfl,eq,adjust q,adjust q',fun _ _ hi => label _ hi⟩
  rw [List.append_assoc] at f
  have eq := List.append_cancel_left f
  subst w
  rw [head_advance]
  exact ⟨[],t₀,u₀,rfl,rfl,q.strip,q'.strip,fun _ _ hi => label _ (by rw [head_advance];exact hi)⟩

end
end GSH.Mixed.Geom.Tape
