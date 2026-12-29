module

public import GSH.Mixed.Geom.Smooth
public import GSH.Mixed.Geom.TapeLater

@[expose] public section

/-! Literal agreement and absence of stamps suffice even
at the shared gap, where both sides inherit the same old
presence value. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}


theorem scan_zero (T : Action α M V) (a : α) (p : Option M)
    {v : Tape α M D d} (pos : 0<headAt v) (clear : ¬Touches v 0) :
    (((scan T p v).1[0]?).getD (a,some T.unit)).2=p := by
  induction v with
  | nil => exact (Nat.not_lt_zero _ pos).elim
  | cons x v ih =>
    cases x with
    | letter a => rfl
    | stamp _ => exact (clear (Or.inl rfl)).elim
    | mark => exact (clear (Or.inl rfl)).elim
    | _ => exact ih pos clear

theorem base_zero (T : Action α M V) (a : α) (u : Tape α M D d)
    {v : Tape α M D d} (pos : 0<headAt v) (clear : ¬Touches v 0) :
    (base T a (u++v) (headAt u)).2=lastGap T u := by
  rw [base,decorated_append,List.getElem?_append_right
    (by rw [decorated_length];exact Nat.le_refl _),decorated_length,
    show headAt u-(letters u).length=0 by exact Nat.sub_self _]
  exact scan_zero _ _ _ pos clear

namespace Calm
variable (q : Calm g.d h x u)
include q

theorem base_nil (T : Action α M V) (a : α) (l : Tape α M D g.d)
    (e : headAt l=h) (lo : h≤i) (hi : i<x) :
    (base T a (l++u) i).2=if h=i then lastGap T l else none := by
  have := q.length
  subst h
  split
  next eq =>
    subst i
    exact base_zero _ _ _ (by omega) (q.clear _ (by omega))
  next ne =>
    rw [←Nat.add_sub_of_le lo,base_later _ _ _ _ (by omega)]
    exact (base_clear T a u _).mpr ⟨by omega,q.clear _ (by omega)⟩

end Calm

namespace Smooth
variable (prf : Smooth a t u x)
include prf

theorem base_eq (T : Action α M V) (early : i<x) :
    base T a t i=base T a u i := by
  obtain ⟨l,v,w,rfl,rfl,p,q,same⟩ := prf
  by_cases lo : i<headAt l
  · rw [base_earlier _ _ _ lo,base_earlier _ _ _ lo]
  apply Prod.ext
  · rw [base_label,base_label,same _ (by omega) early]
  rw [p.base_nil T a l rfl (by omega) early,q.base_nil T a l rfl (by omega) early]

theorem active (early : i<x) (live : Active t i) : Active u i := by
  obtain ⟨l,v,w,rfl,rfl,p,_,_⟩ := prf
  obtain ⟨k,j,y,r,h,act⟩ := live
  rcases h.split with ⟨r,h,_⟩|h
  · exact (h.append w).active act
  have := (p.exits h).2 act
  unfold width headAt at *
  omega

theorem bridge_eq (T : Action α M V) (early : i+10*g.d<x) :
    bridge T a t i ↔ bridge T a u i := by
  have eq : Active t i ↔ Active u i :=
    ⟨prf.active (by omega),prf.symm.active (by omega)⟩
  rw [bridge,bridge,eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,pos,small,h⟩
    exact ⟨p,pos,small,h.congr (fun _ _ _ => prf.base_eq T (by omega))⟩
  · rintro ⟨p,pos,small,h⟩
    exact ⟨p,pos,small,h.congr (fun _ _ _ => prf.symm.base_eq T (by omega))⟩

theorem signal_eq (T : Action α M V) (early : i+10*g.d < x) :
    signal T a t i=signal T a u i := by
  rw [signal,signal,prf.bridge_eq T early,prf.base_eq T (by omega)]

end Smooth
end
end GSH.Mixed.Geom.Tape
