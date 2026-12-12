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
    # Use the all-index fermionic lower bound. The JetProductBound and
    # the extra computations of only indices one and two are independent.
    short('TwoSeriesModelCharBlocks','uses the model at arbitrary index.',
        [('import VOA.Examples.TwoSeriesStrictLevelOne','import VOA.Examples.TwoSeriesStrictEndpoint')])
    short('TwoSeriesMembershipLine','uses the socle theorem at arbitrary index.',
        [('import VOA.Examples.TwoSeriesModelSocleLevelOne','import VOA.Examples.TwoSeriesModelSocleEndpoint')])
    short('TwoSeriesModelCharLower','retains finite dimensionality at all indices.',
        stop='/-! ### Weights -/',end='\nend\nend VOA.TwoSeries.ModelChar\n')
    ident=EX/'JetFermionicIdentity.lean'
    s=lib[ident].decode()
    a=s.index('theorem sum_gaussian_eq_pairSum')
    b=s.index('/--',a)
    data[ident]=(s[:s.index('import ')] +
        '-- Atlas 28 uses the Gaussian sum identity for arbitrary n.\n'
        'import VOA.Commutative.QBinomialFiniteSum\n'
        'import VOA.Examples.JetFermionicMoment\n'
        'import VOA.Examples.JetProductCount\n\n'+
        s[s.index('namespace VOA.JetFermionic'):s.index('noncomputable section')]+
        'noncomputable section\n\n'+s[a:b].rstrip()+'\n\nend\nend VOA.JetFermionic\n').encode()
    endpoint=EX/'TwoSeriesModelCharEndpoint.lean'
    s=lib[endpoint].decode()
    data[endpoint]=(s[:s.index('/-!')] +
        '-- Atlas 28 uses the model character estimate for every positive n.\n'+
        s[s.index('namespace VOA.TwoSeries.ModelChar'):s.index('noncomputable section')]+
        'noncomputable section\n\n'+
        s[s.index('theorem twoSeriesModelCharacter_all'):s.index('/-- The fermionic lower bound holds')]+
        s[s.index('def twoSeriesStrictModel_all'):]).encode()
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
