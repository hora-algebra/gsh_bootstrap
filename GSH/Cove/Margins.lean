module

public import GSH.Cove.Finish

@[expose] public section

/-!
Freely replacing a previous episode does not introduce a
mate across an intervening common strip. The right endpoint
can itself start on a zero-width symbol.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
variable {a a' c c' z z' : PortRef A M V D b Aux d}
    {u v w x t y r t' : Program A M V D b Aux d}
    {f g : Frame A M (Record D M V b Aux) d}

variable {i j : Nat}

theorem before_output (pos : 0<L) (wf : WellFormed L v)
    (seen : Finished (u++v) i a.kind a.data.val.endTrim a.saved r)
    (late : i≤headAt u) (active : a.kind≠.passive) :
    ∃ w, Finished u i a.kind a.data.val.endTrim a.saved w := by
  rcases seen.split with ⟨w,h,_⟩|k
  · exact ⟨w,h⟩
  have := k.active_after wf active
  change (L:Int)≤(i:Int)-(headAt u:Int) at this
  omega

theorem strip (pos : 0<L)
    (old : t=u++w++x) (newer : t'=v++w++y)
    (wf : WellFormed L t) (after_ : WellFormed L y) (wide : 3*d<headAt w) :
    Behind L t t' (headAt (u++w)) (headAt (v++w)) := by
  intro z yes earlier close
  obtain ⟨r,seen⟩ := completed yes
  rw [newer] at seen
  obtain ⟨r',oldPart⟩ := before_output pos after_ seen earlier yes.long.2.2
  rw [head_advance] at close earlier
  rcases oldPart.split with ⟨_,k,_⟩|k
  · have h : (z.output:Int)≤headAt v := k.bounds.2
    omega
  have l : headAt v≤z.output := by
    have h : 0≤(z.output:Int)-headAt v := k.bounds.1
    omega
  let j := headAt u+(z.output-headAt v)
  have current : Finished t (j:Int) z.kind z.data.val.endTrim z.saved (r'++x) := by
    have e := (k.prepend u).append x
    rw [old,show (j:Int)=width u+((z.output:Int)-width v) by
      change (j:Int)=(headAt u:Int)+((z.output:Int)-headAt v)
      unfold j;omega]
    exact e
  obtain ⟨a,h,e,g⟩ := recorded wf current yes.long.2.2
  exact ⟨a,h,by rw [e,head_advance,head_advance];unfold j;omega,g⟩

theorem extend_past (pos : 0<L)
    (old : t=w++x) (newer : t'=w++y)
    (wf : WellFormed L t) (after_ : WellFormed L y) :
    Behind L t t' (headAt w) (headAt w) := by
  intro z yes early _
  obtain ⟨r,h⟩ := completed yes
  rw [newer] at h
  obtain ⟨r',g⟩ := before_output pos after_ h early yes.long.2.2
  obtain ⟨a,yes,e,g⟩ := recorded wf (old.symm ▸ (g.append x)) yes.long.2.2
  exact ⟨a,yes,by rw [e],g⟩

end Cove
end
end GSH.Fixture

