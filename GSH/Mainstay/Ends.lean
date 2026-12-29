module

public import GSH.Mainstay.Anchor

@[expose] public section

/-!
Both positions in the common suffix are relative readings.
In particular no absolute value of the preceding length is
needed to determine the commanded output trim.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom Avoider
variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}

namespace AlignedTail
variable (h : AlignedTail K u v a b F G)
include h

variable (rule : Controls K d (F.plan K u p) (G.plan K v q))
include rule

theorem output : F.output K u p+b=G.output K v q+a :=
  h.relative rule.a.v_bounds.2.2 rule.b.v_bounds.2.2 rule.displacement

omit h in theorem common : (F.plan K u p).stamp K=(G.plan K v q).stamp K :=
  rule.preliminary.2.1

theorem deleted_power (stable : Geom.Stable T K) (hit : (F.plan K u p).stamp K) :
    T.prod (F.deleted K u p)=T.prod (G.deleted K v q) := by
  have block : F.template R=G.template R :=
    by rw [←h.west.block,←h.east.block,h.phase,h.pair.period]
  rw [Run.deleted,Run.deleted,←block]
  exact rule.powers stable _ hit

theorem initial (stable : Geom.Stable T K) :
    F.initial K u p T=G.initial K v q T := by
  rw [Run.initial,Run.initial,←rule.preliminary.2.1,h.pair.period]
  split
  · rename_i hit
    rw [h.deleted_power rule stable hit.1]
  rfl

theorem terminal (stable : Geom.Stable T K) :
    F.terminal K u p T=G.terminal K v q T := by
  rw [Run.terminal,Run.terminal,←rule.preliminary.2.1,h.pair.period]
  split
  · rename_i hit
    rw [h.deleted_power rule stable hit.1]
  rfl

end AlignedTail
end GSH.Fixture

