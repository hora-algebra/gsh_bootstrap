module

public import GSH.Mixed.Geom.LaterSites
public import GSH.Mixed.Geom.Inward

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

/-- At a high sender we keep the tape in three forms. On the full
    physical tape t retain its literal prefix v up to the next seal.
    A change of the earlier history in v gives the actual episode u.
    The two margins are measured in units of δ on the clock. -/
structure Link (F : Almanac T R s C L Y) (t v u : Geom.Tape A M Y g.d)
    (n m i i' fore aft : Nat) : Prop where
  old : WellFormed L t
  future : Inward F t v i aft
  past : Late F v u n m
  start : n≤i
  pos : i+m=i'+n
  room : (F.line t).clock s.δ n+fore*s.δ≤(F.line t).clock s.δ i

end
end GSH.Relocation
