module

public import GSH.Endorse.Prior
public import GSH.Settling.Authorize

@[expose] public section

set_option autoImplicit false
namespace GSH.Endorse
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues
open Journal Hot
open GSH.Mixed.Cold.PortPack
variable {J₀ : Dispatching F} {E₀ : Ledger F}
    {log log' : Journal A M (Record D M V b Aux) g.d} {σ τ : RegisterState A M V D b Aux g.d}
    {hist : Replacement p} {l₀ : Nat} {χ : Color p}

open Dispatch Settling
variable {H : Type} {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S₀ : Dispatch.Station K P} {G₀ : Board K H (Record D M V b Aux) g.d}
    {i₀ x₀ n₀ : Nat} {before₀ : In p V} {later₀ : Out p M V}
    {post : Option Nat} {msg : HName p} {value : F.Prompt S₀ G₀}
    {tag : S₀.tag} {req : Instructions D M V}
    {pt : WellFormed L t} {size : PortPack.Sized E₀ (l₀+3)}

theorem now (voice : E₀.voice=F.voices U value)
    (ok : Authorized F S₀ G₀ u i x₀ q before₀ later₀ post msg) :
    ColumnsAt U 0 (Future.place (.high before₀.1) i) (E₀.voice.column u i) := by
  rw [voice]
  change ColumnsAt _ _ _ (F.highColumnAt S₀ G₀ U u i)
  have v := F.column_same S₀ G₀ U (t:=u) (i:=i)
  rw [Almanac.highColumn,ok.desk] at v
  exact v

theorem later (voice : E₀.voice=F.voices U value)
    (ok : Authorized F S₀ G₀ u i x₀ q before₀ later₀ post msg)
    (atA : F.anchor S₀ G₀ u i=n₀) :
    RowsAt U 0 (Beacon.Past.atEnd (.high later₀.1.Z later₀.1.z) n₀) (E₀.voice.row u i) := by
  rw [voice]
  change RowsAt _ _ _ (F.highRowAt S₀ G₀ U u i)
  have v := F.row_same S₀ G₀ U (t:=u) (i:=i)
  rw [Almanac.highRow,ok.desk,atA] at v
  exact v

theorem approved (fin : F.Final) (ca : Causal E₀) (voice : E₀.voice=F.voices U value)
    (live : Attend (F.changed log) i)
    (ok : Authorized F S₀ G₀ (erase log) i x₀ q (S₀.west tag) later₀ post msg)
    (wait : Cold.Pending log r)
    (same : Smooth R.letter t (erase log) i)
    (tagged : S₀.read tag=req.call)
    (chosen : req.Ready (queried (anchors size pt i hist r) F t miss i anchor h) i anchor) :
    Archive.allows E₀ hist log r i (E₀.announce log i) := by
  have app : Approach F log t r i i :=
    ⟨fin,ok.valid.1,pt,wait,same.symm,Nat.le_refl _,fun _ _ a => a,fun _ e _ => e⟩
  have e := now voice ok
  change ColumnsAt U 0 (Future.place (.high (S₀.read tag).1.x) i) _ at e
  rw [tagged] at e
  exact Prior.checked app ca live e (l₀:=l₀) chosen.left

end
end GSH.Endorse
