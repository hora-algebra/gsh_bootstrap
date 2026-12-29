module

public import GSH.Mixed.Cursor

@[expose] public section

/-! The common history ends strictly before the latest paired pulse. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M V D I : Type} {d q : Nat} {a : α}
    {Q : Inquiry (Symbol α M D d) I V} {read : Q.Reader} {T : Action α M V}
    {b : V} {t t' x x' y y' u v e : Tape α M D d}

theorem Replay.from_history (g : Replay T read t t')
    (p₀ : t=e++x) (p₁ : t'=e++y) (z : V) :
    ∃ value, read.pass T (read.C.act e,z) x=(read.C.act t,value) ∧
      read.pass T (read.C.act e,z) y=(read.C.act t',value) := by
  refine ⟨_,Prod.ext ?_ rfl,Prod.ext ?_ (g e x y p₀ p₁ z).symm⟩
  · rw [read.control];exact (read.C.run_act e x).trans (congrArg _ p₀.symm)
  rw [read.control];exact (read.C.run_act e y).trans (congrArg _ p₁.symm)

namespace PrefixPair
variable (h : PrefixPair a q t x u t' y v)
include h

theorem replay_left (test : Q.Tests) (laws : Laws T)
    (g : Replay T read t t') (first : Pulse Q T t x b) (second : Pulse Q T t' y b)
    (before : headAt e<headAt t) (p₀ : t++x=e++x') (p₁ : t'++y=e++y') (z : V) :
    (read.pass T (read.C.act e,z) x').2=(read.pass T (read.C.act e,z) y').2 := by
  obtain ⟨x₀,f,rfl⟩ := split_prior before p₀.symm
  obtain ⟨y₀,f',rfl⟩ := split_prior (h.same ▸ before) p₁.symm
  obtain ⟨val₀,left,right⟩ := g.from_history f f' z
  rw [read.pass_append,read.pass_append,left,right,read.total test laws first,
    read.total test laws second,h.price laws]

end PrefixPair

end
end GSH.Mixed.Cold
