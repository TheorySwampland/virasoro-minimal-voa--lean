"""Summarize the actual isolated statement, export and comparator commands."""
import json
from judge import arena,config,sha,SRC,exporter_args
from restore import ROOT,check_files

def main():
    check_files()
    targets=exporter_args()
    rows=[json.loads(l) for l in (arena/'record.jsonl').read_text().splitlines()]
    docs={'toolchain':(SRC/'comparator/lean-toolchain').read_text().strip(),
          'targets':targets,'comparator_config':json.loads(config.read_text()),
          'input':{k:sha(SRC/'comparator'/k) for k in ['Challenge.lean','Definition.lean']},
          'steps':[]}
    for r in rows:
        phase=r['phase']
        step={k:v for k,v in r.items() if k!='command'}
        step['arguments']=[str(i).replace(str(ROOT),'$UNIT').replace(str(ROOT.parents[3]),'$RESEARCH')
                              .replace(str(ROOT.home()),'$HOME') for i in r['command']]
        docs['steps'].append(step)
    out=ROOT/'work/verification'
    (out/'judge.json').write_text(json.dumps(docs,indent=2,ensure_ascii=False)+'\n')
    if rows and rows[-1]['phase']=='compare':
        path=arena/'result.json'
        if sha(path)!=rows[-1]['output_sha256']:raise ValueError('different comparator output')
        report=json.loads(path.read_bytes())
        (out/'comparator.json').write_bytes(path.read_bytes())
        print('reported judgement',report['judgement'],'sandboxed',report['sandboxed'])
    print('recorded',len(rows),'steps')

if __name__=='__main__':main()
