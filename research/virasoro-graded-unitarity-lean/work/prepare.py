"""Recover the selected upstream sources from the immutable release."""
from imports import *
from hashlib import sha256
import json, shutil, tarfile, urllib.request

revision = 'faedf8eb9e3fe275d3ac09e645aac694e496e965'
tar_name = ROOT/'work/cache/leanvoa.tar.gz'
seeds = ['VOA.Examples.'+name for name in sys.argv[1:]] or ['VOA.Examples.VirasoroLengthTwoLayerPositive']
if not source.exists():
    tar_name.parent.mkdir(exist_ok=True)
    if not tar_name.exists():
        urllib.request.urlretrieve('https://codeload.github.com/Fedor-Popov/Lean_VOA/tar.gz/'+revision, tar_name)
    if sha256(tar_name.read_bytes()).hexdigest()!='dd36f0f9d5490b5d870da0b08ef930cb82c6675e41e2f808361c84513f07f129':
        raise ValueError('check the release archive')
    with tarfile.open(tar_name) as a:
        prefix=f'Lean_VOA-{revision}/'
        for member in a:
            if not member.isfile() or not member.name.startswith(prefix+'VOA/'): continue
            dest=source/member.name[len(prefix):]
            if not dest.resolve().is_relative_to(source.resolve()): raise ValueError(dest)
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_bytes(a.extractfile(member).read())
t=summary(seeds)
out=ROOT/'output'
for name in t:
    dst=out/file(name)
    dst.parent.mkdir(exist_ok=True, parents=True)
    if not dst.exists():
        shutil.copyfile(source/file(name),dst)
(ROOT/'work/cache/order.txt').write_text('\n'.join(t)+'\n')
print('First dependencies:', t[:14])
