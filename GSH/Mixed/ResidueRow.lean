module

public import GSH.Mixed.Similar

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
open Mix.Residues

theorem shift_same {x y : Int} (e : x%U.total=y%U.total)
    (a : Forecast.Address) :
    U.channel.table.shift x a=U.channel.table.shift y a := by
  obtain ⟨l,t,g⟩ := orders U
  have k (i : Int) : (i-x)%U.total=(i-y)%U.total := congr_sub rfl e
  simp only [Forecast.Table.shift,Channels.table]
  rw [down (k _) l,down (k _) t,down (k _) g]

theorem Start.held_same {x y : Int} (e : x%U.total=y%U.total) (u : Start p M V) :
    u.held x=u.held y := by
  have k : (-x)%U.total=(-y)%U.total := by
    simpa only [Int.zero_sub] using congr_sub (u:=x) (v:=y) (rfl : (0:Int)%U.total=_) e
  have eq (r : Row p) : r.shift (-x)=r.shift (-y) := by
    apply Row.revealed
    rw [Row.shifted U.channel,Row.shifted U.channel]
    simp only [Forecast.Table.store,shift_same k]
  simp only [held,eq]

theorem archival.same {x y : Int} (e : x%U.total=y%U.total)
    (h : Replacement p) (t : Nat) (m : Message p) :
    archival U i h x t m ↔ archival U i h y t m := by
  simp only [archival,Forecast.Table.offer,shift_same e]

end
end GSH.Mixed.Cold

