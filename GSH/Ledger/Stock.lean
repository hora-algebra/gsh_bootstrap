module

public import GSH.Ledger.Outcome

@[expose] public section

/-!
All finite auxiliary alphabets are supplied before the
staged theorem. Physical calibration of a plain tag uses
only its label and auxiliary data. There is no dependence
on a reading from the new clock.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical

def demand (U : Fin 2 → Type) : Demand 2 := fun i _ => U i × Overhead

structure Plan (E U : Fin 2 → Type) (H G C : Type) where
  high : E 0 → Option H
  group : H → G
  color : H → C
  trunc : Int
  wide : 2≤trunc
  pad : E 1 → U 1 → Int
  valid : ∀ t v, Digit trunc (pad t v)

structure Stock (R : Plan E U H G C) (c : Nat) where
  a : Ready E (demand U) 100000 4 c
  p : LowPulse.Keys a H G C
  r : Payload a U
  L : Layout p r
  high : p.high=R.high
  group : p.group=R.group
  color : p.color=R.color
  size : L.trunc=R.trunc
  paid : ∀ t, L.pad (a.onF t)=R.pad (a.R.label 1 t).1 (r.data (a.onF t)).1

def leaves (a : Ready E (demand U) 100000 4 c) : Payload a U where
  split := fun _ x => x
  full := fun _ x => ⟨x,rfl⟩

theorem stocked (R : Plan E U H G C) (he : ∀ i, Listed (E i)) (hu : ∀ i, Listed (U i))
    (groups : Listed G) (colors : Listed C) (c : Nat) : Nonempty (Stock R c) := by
  obtain ⟨a⟩ := LowPulse.ready (D:=demand U) he
    (fun i _ => (hu i).prod overhead) (by decide : (0:Int)<100000) 4 c
  obtain ⟨A⟩ := address (tag_listed a.P)
  obtain ⟨pal⟩ := Signals.palette colors (δ:=2000) (by decide)
  let p : LowPulse.Keys a H G C := ⟨R.high,R.group,R.color,groups,colors,pal⟩
  let r := leaves (U:=U) a
  let f := fun t : a.T => if e : t.1=1 then
    R.pad (cast (congrArg E e) (a.R.label t.1 t.2).1) (cast (congrArg U e) (r.data t).1)
    else 0
  have h : ∀ t, Digit R.trunc (f t) := by
    intro t
    unfold f
    split
    · exact R.valid ..
    · exact ⟨Int.le_refl _,by have := R.wide;omega⟩
  have z : ∀ t, f (a.onA t)=0 := by intro t;simp [f,Ready.onA]
  let L : Layout p r := ⟨A,R.trunc,R.wide,f,h,z,by decide,by decide⟩
  refine ⟨a,p,r,L,rfl,rfl,rfl,rfl,?_⟩
  intro t
  change f (a.onF t)=_
  simp [f,Ready.onF]

end
end GSH.Ledger

