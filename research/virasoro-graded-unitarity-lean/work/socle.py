"""Use the uniform two-series proof without the separate Lee–Yang applications."""
from pathlib import Path
EX=Path('VOA/Examples')
def socle_files(lib):
    data={}
    def short(key,why,repl=(),stop=None,end=''):
        f=EX/(key+'.lean')
        s=lib[f].decode()
        if stop:
            s=s[:s.index(stop)].rstrip()+'\n'+end
            # The upstream introduction also describes the removed special case.
            intro=s.index('/-!\n')
            after=s.index('\n-/\n',intro)+len('\n-/\n')
            s=s[:intro]+s[after:]
        i=s.index('import ')
        s=s[:i]+'-- Atlas 28 '+why+'\n'+s[i:]
        for before,after in repl:
            if s.count(before)!=1:raise ValueError((key,before))
            s=s.replace(before,after)
        data[f]=s.encode()
    short('TwoSeriesCharacterGU','uses only the all-index character.',
        [('import VOA.Examples.LYGramRankCharacter\n','')])
    short('JetProductEndpoint','retains only the jet series identity and bound.',
        [('import VOA.Examples.LYGramEndpoint\n','')],'namespace VOA.AdamovicSymbol')
    short('JetFermionicIdentity','omits the separate Lee–Yang transfer.',stop='namespace VOA.AdamovicSymbol')
    short('AdamovicDescCyclic','uses the level-independent part of the detection argument.',
        [('import VOA.Examples.JetFermionicIdentity','import VOA.Examples.AdamovicSymbolDescent')],
        '/-! ### Specialization to `L_{-4/3}', '\nend Desc\nend\nend VOA.AdamovicSymbol\n')
    short('TwoSeriesKoszulLeeYang','retains the finite-subspace rank lemma only.',
        [('import VOA.Examples.TwoSeriesLeeYang\n',''),
         ('open VOA.ConcreteHodge VOA.LeeYangTransferAssembly VOA.LeeYangShortcut\n'
          'open VOA.SymbolModel VOA.KoszulResidual VOA.KoszulConcrete VOA.CyclicEval VOA.LevelOneHeis\n'
          'open VOA.AdamovicSymbol GradedUnitaryCohomology\n','')],
        '/-- The proved level-one cyclic dual vectors','\nend\nend VOA.TwoSeries\n')
    short('TwoSeriesSpectrumModel','keeps all-index socle transport and the three jet commutators.',
        [('import VOA.Examples.TwoSeriesSpectrumLeeYang','import VOA.Examples.TwoSeriesSpectrumCore\n'
          'import VOA.Examples.TwoSeriesSocleDual\nimport VOA.Examples.SymbolModelJet')],
        '/-- **The commutation facts with `e₀` on the jet image','\nend\nend VOA.TwoSeries\n')
    model=EX/'TwoSeriesSpectrumModel.lean'
    data[model]=data[model].replace('The model at `n = 1`: the jet image `A_r`'.encode(),
        'Jet commutators used by the all-index model'.encode())
    return data
