module

public import GSH.Incidence.Side

@[expose] public section

/-!
The order U.total suffices for every signed and weak comparison.
This follows already from the simultaneous solver by giving it
zero input and comparing two representatives.
-/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}
open Geom Beacon
variable {d : Nat} {k j : Kind}
    {r t : Record D M V b Aux} {l z l' z' x y : Int}
open Mix.Residues
variable {δ : Int}

theorem orders (U : Tables p) : (p.single:Int)∣U.total ∧
    (p.opposite:Int)∣U.total ∧ (p.binary:Int)∣U.total := by
  obtain ⟨a,h⟩ := U.crt 0 0 0 0 0
  obtain ⟨f,g,k,_⟩ := h a rfl
  obtain ⟨u,v,w,_⟩ := h (U.total+a) (by rw [Int.add_emod,Int.emod_self,Int.zero_add,Int.emod_emod])
  have aux {m : Int} (e : (U.total+a)%m=a%m) : m∣U.total := by
    have yes := congr_sub (u:=a) e rfl
    rw [Int.add_sub_cancel,Int.sub_self,Int.zero_emod] at yes
    exact Int.dvd_of_emod_eq_zero yes
  rw [←U.left,←U.right,←U.bin]
  exact ⟨aux (u.trans f.symm),aux (v.trans g.symm),aux (w.trans k.symm)⟩

def EqAt (U : Tables p) (δ x y : Int) := x%U.total=(y-δ)%U.total

namespace EqAt
variable {x' y' i : Int}

theorem zero : EqAt U 0 x y ↔ x%U.total=y%U.total := by simp [EqAt]

theorem move (U : Tables p) (δ x : Int) : EqAt U δ x (x+δ) := by simp [EqAt]

theorem add (a : EqAt U δ x y) (i : Int) : EqAt U δ (x+i) (y+i) := by
  unfold EqAt
  rw [show y+i-δ=y-δ+i by omega]
  exact congr_add a rfl

theorem sub (a : EqAt U δ x y) (i : Int) : EqAt U δ (x-i) (y-i) := by
  unfold EqAt
  rw [show y-i-δ=y-δ-i by omega]
  exact congr_sub a rfl

theorem dif (a : EqAt U δ x y) (b : EqAt U δ x' y') :
    (x-x')%U.total=(y-y')%U.total := by
  rw [show y-y'=y-δ-(y'-δ) by omega]
  exact congr_sub a b

theorem place (a : EqAt U δ x y) :
    U.channel.table.shift 0 (Forecast.pos x)=U.channel.table.shift δ (Forecast.pos y) := by
  obtain ⟨f,g,h⟩ := orders U
  simp only [Forecast.Table.shift,Forecast.pos,Channels.table,Int.sub_zero]
  rw [down a f,down a g,down a h]

end EqAt
end
end GSH.Incidence
