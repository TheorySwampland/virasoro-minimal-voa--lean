"""Extract the universal corrected-word lemmas at their original level of generality.

The source files in LeanVOA also build BRST and leading-symbol interfaces.
Those specialized interfaces play no role in the horizontal-mode argument.
All declaration bodies are copied verbatim with a change of namespace.
"""
from pathlib import Path

NAME=Path('Atlas28/CorrectedSource.lean')
HEAD="""/-
Copyright (c) 2026 Fedor Popov. All rights reserved.
Released under Apache 2.0 license as described in VOA/LICENSE.
Authors: Fedor Popov

Atlas 28 selection from LeanVOA faedf8eb9e3fe275d3ac09e645aac694e496e965.
Only the universal lemmas from the four files named below are included.
The imports, local context and namespace have changed. The definitions
and proofs are preserved. See work/current_word.py for the extraction.
-/
import VOA.Examples.AffineSl2GoodFiltration

set_option maxSynthPendingDepth 3
noncomputable section

namespace Atlas28.CorrectedSource

open VOA VOA.VertexOperatorAlgebra
open VOA.AffineVOA VOA.AffineVOA.Inst VOA.AffineVOA.CorrectedR

section
variable {ι : Type*} {N : Type*} [AddCommGroup N] [Module ℂ N]

"""

def extract(ported):
    def select(name,*intervals):
        p=Path('VOA/Examples')/(name+'.lean')
        txt=ported[p].decode()
        blocks=[]
        for a,b in intervals:
            i=txt.index(a)
            j=txt.index(b,i)
            blocks.append(txt[i:j].rstrip()+'\n\n')
        return '-- From '+str(p)+'\n'+''.join(blocks)
    return (HEAD+
        select('JetStrictSqueeze',('/-- If `P e ≤ J e`','/-- A map respecting gradings'))+
        'end\n\nvariable (k : ℂ) (hk : k + 2 ≠ 0)\n\n'+
        select('BRSTGoodnessMatter',('/-- **A nonnegative current mode','/-- The flag shift of a current mode'))+
        select('AdamovicSymbolWords',('/-- The creation operator of a letter','theorem generatorState_mem_piece_one'),
              ('theorem letterOp_current','/-- **The commutator calculus on corrected words'))+
        select('AdamovicSymbolDescent',('/-- The conformal weight of a corrected letter','theorem wordWt_eq'),
              ('theorem correctedWordState_mem_grading','theorem wordSpanWt_le_piece'),
              ('theorem piece_le_iSup_wordSpanWt','theorem lowerP_le'))+
        'end Atlas28.CorrectedSource\n\n#check @Atlas28.CorrectedSource.correctedPiece_J_nonneg\n#check @Atlas28.CorrectedSource.weightPiece_le_wordSpanWt\n#print axioms Atlas28.CorrectedSource.correctedPiece_J_nonneg\n#print axioms Atlas28.CorrectedSource.weightPiece_le_wordSpanWt\n').encode()

if __name__=='__main__':
    import argparse
    from restore import OUT, DRAFT, upstream, port_snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='write only when absent')
    args=parser.parse_args()
    ported,_=port_snapshot(upstream())
    text=extract(ported)
    path=OUT/NAME if (OUT/NAME).exists() else DRAFT/NAME
    if args.write:
        with path.open('xb') as dst: dst.write(text)
    if path.read_bytes()!=text: raise ValueError(path)
    print('matches selection',path.name,len(text.splitlines()),'lines')
