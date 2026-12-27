function sys = sxModel(name, parallel)
% the CORA object of the SpaceEx model NAME.xml of this folder, converted into a temporary folder;
% parallel (default true): a parallel hybrid automaton (or a hybrid one), false: the flat automaton
if nargin < 2, parallel = true; end
here = fileparts(mfilename('fullpath'));
out = tempname; mkdir(out); addpath(out);
id = ['sx_' name num2str(parallel) '_' num2str(randi(1e6))];
evalc('spaceex2cora(fullfile(here, [name ''.xml'']), parallel, [], id, out)');
rehash;
sys = feval(id);
end
