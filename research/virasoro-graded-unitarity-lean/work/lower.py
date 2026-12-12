"""Retain the general Kac and Feigin–Fuchs lemmas for the (2, 2n+3) rank bound.

Keep the original namespaces and proofs of the selected declarations.
No use of the classification of VOAs of central charge one.
"""
from pathlib import Path
if __package__:from .jet import between
else:from jet import between

CONE=Path('VOA/Classification/COne')
VIR=CONE/'VirasoroCOne.lean'
FF=CONE/'FeiginFuchsLower.lean'
EX=Path('VOA/Examples')
BSA=EX/'VirasoroVermaBSAAllLevels.lean'
VAC=EX/'VirasoroVacuumExactSequence.lean'

def lower_files(lib):
    v,ff,bsa,vac=(lib[f].decode() for f in (VIR,FF,BSA,VAC))
    data={}
    data[VIR]=v[:v.index('import VOA.')]+"""-- Atlas 28 retains the general partition bijection, Kac formula and
-- local composition series definition. All c=1 applications are omitted.
import VOA.Core.VertexOperatorAlgebra
import VOA.Examples.VirasoroScreeningKacRoots
import VOA.Examples.VirasoroVermaQuotientDimensions
import Mathlib.Combinatorics.Enumerative.Partition.Basic

open Finset
"""+between(v,'attribute [local instance 100]','/-! ## Euler')+between(
        v,'/-- `VermaPartitions n` (creation multisets','/-- The partition series as Mathlib')+between(
        v,'/-- The Kac determinant formula evaluated','/-- `c(t) = 13')+between(
        v,'def VirLocalCompositionSeries : Prop','/-- **The formal step of I1.')+"""end VOA.Classification.COne
end
"""
    translation=between(vac,'/-- The translation descendant of the weight-zero','/-- The genuine representation map')
    data[BSA]=bsa.replace('import VOA.Examples.VirasoroVacuumExactSequence',
        '-- Atlas 28 moves only translation_highest from VirasoroVacuumExactSequence.\n'
        'import VOA.Examples.VirasoroVermaEigenspaces').replace('/-- At level two the undivided',
        translation+'/-- At level two the undivided')
    data[FF]=ff[:ff.index('import VOA.')]+"""-- Atlas 28 keeps the shared coordinate, deformation and determinant
-- arguments. The application to degenerate modules at c=1 is omitted.
import VOA.Classification.COne.VirasoroCOne
import VOA.Examples.VirasoroVermaBSAAllLevels
import VOA.Examples.VirasoroVermaSingularEmbedding

"""+between(ff,'open Finset\n','end Cont')+'end Cont\n\n'+between(
        ff,'/-- Partition numbers.','def phi (μ')+between(
        ff,'/-- Extending a linearly independent family','end LinAlg')+between(
        ff,'theorem bsa_singular (t','set_option maxHeartbeats 2000000 in\n/-- **The Feigin')+"""end VOA.Classification.COne.FFLower
end
"""
    # Only three counting lemmas and the general continuity / kernel
    # argument are shared. The order computation at 2/5 is unnecessary.
    count,rank=(EX/('LYGram'+key+'.lean') for key in ['Count','Rank'])
    c,r=(lib[f].decode() for f in (count,rank))
    data[count]=c[:c.index('import VOA.')]+"""-- Atlas 28 retains the three general counting lemmas.
import VOA.Classification.COne.FeiginFuchsLower
import VOA.Examples.RRLowerPartition

"""+between(c,'open Finset','theorem ee_le_of_pp_ne')+between(
        c,'/-- The term of a Kac-label sum','theorem aLY_cast')+between(
        c,'theorem sgn_split','/-- **The Kac orders at the Lee')+"""end VOA.RRLower.LYGram
end
"""
    data[rank]=r[:r.index('/-!')]+"""-- Atlas 28 retains the general BSA continuity and matrix arguments.
-- The singular specialization used below is the uniform two-series proof.
"""+between(r,'open Finset','theorem charge_cont0')+between(
        r,'theorem eq_at','/-! ## The corank bound at the Lee')+between(
        r,'theorem card_vp_one','/-- **The level-')+"""end VOA.RRLower.LYGram
end
"""
    gram=EX/'TwoSeriesCharacterGramRank.lean'
    data[gram]=order_argument(lib[gram].decode())
    return {f:s.encode() for f,s in data.items()}

def order_argument(text):
    # Avoid normalizing the determinant, the evaluation point and the
    # partition-cardinality instances when elaborating the limiting argument.
    pre=text.index('/-- **The level-')
    split=text.index('  have hord : bQ n m + k ≤ aQ n m := by')
    stop=text.index('  have hrn :=',split)
    body=text[text.index('    by_contra hlt',split):stop]
    for old,new in [('bQ n m','b'),('aQ n m','a'),
        ('VOA.Classification.COne.FFLower.pp m','p'),
        ('dT_cont0 n _ _ e f','hT'),('t0 n','z'),('GRq_cont n m','hG'),('GBq_cont n m','hB'),
        ('Q.eval (vermaBSACharge t)','V t'),('GBq n m','B'),('GRq n m','G'),
        ('(diag_ne _)','hK'),('GRq_ne n m','hne'),('hγ_cont.pow _','hγ_cont.pow p')]:
        body=body.replace(old,new)
    body=body[:body.index('    have hlim :=')] + """    have hd : ContinuousAt (fun t => t - z) z := continuousAt_id.sub continuousAt_const
    have hleft := mulAt (mulAt (powAt hT 2) (continuousAt_const (y := K))) hG
    have hright := mulAt (powAt hd r)
      (mulAt (mulAt (powAt hγ_cont p) (mulAt (continuousAt_const (y := Km)) hB))
        (mulAt (powAt huu_cont k) hQc))
    have hlim := eq_at hleft hright hF'
""" + body[body.index('    have hL1 :'):]
    aux="""-- Atlas 28 factors out Popov's order argument before specializing the
-- functions to determinants. The local variables are the same as below.
private theorem mulAt {f g : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z) :
    ContinuousAt (fun x => f x * g x) z := hf.mul hg

private theorem powAt {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) (d : ℕ) :
    ContinuousAt (fun x => f x ^ d) z := hf.pow d

set_option maxHeartbeats 400000 in
private theorem order_of_curve (z K Km : ℂ) (a b p k : ℕ) (dT γ G B uu V : ℂ → ℂ)
    (hT : ContinuousAt dT z) (hγ_cont : ContinuousAt γ z) (hG : ContinuousAt G z)
    (hB : ContinuousAt B z) (huu_cont : ContinuousAt uu z) (hQc : ContinuousAt V z)
    (hM : dT z ≠ 0) (hK : K ≠ 0) (hne : G z ≠ 0)
    (hF : ∀ᶠ t in 𝓝[≠] z, dT t ^ 2 * K * ((t - z) ^ a * G t) =
      γ t ^ p * (Km * ((t - z) ^ b * B t)) * (((t - z) * uu t) ^ k * V t)) :
    b + k ≤ a := by
    have hev : ∀ᶠ t in 𝓝[≠] z, t ≠ z := eventually_mem_nhdsWithin
"""+body.replace('with t h ⟨_, ht1, _⟩','with t h ht1')+"""
set_option maxHeartbeats 600000 in
"""
    inst="""  have hord : bQ n m + k ≤ aQ n m :=
    order_of_curve (t0 n) K Km (aQ n m) (bQ n m) (VOA.Classification.COne.FFLower.pp m) k
      dT γ (GRq n m) (GBq n m) uu (fun t => Q.eval (vermaBSACharge t))
      (dT_cont0 n 1 m e f) hγ_cont (GRq_cont n m) (GBq_cont n m) huu_cont hQc
      hM (diag_ne (1 + m)) (GRq_ne n m) hF
"""
    return (text[:pre]+aux+text[pre:split].replace('      linear_combination -I0',
        '      rw [← mul_assoc (betaT t 1)]\n      exact I0.symm')+inst+text[stop:])
